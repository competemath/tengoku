#!/usr/bin/env python3
"""isnad.py — the identity of a theorem (docs/isnad.md).

The Lean program `tengoku-isnad` (TengokuIsnad.lean) writes the canonical form of each theorem's elaborated statement; this hashes it (sha256,
here, so the hashing is auditable and does not depend on Lean's `String.hash`) and names it. Everything here is a pure function of those lines
except `id`, `verify` and `selftest`, which run the Lean program.

  isnad.py explain <id | tag line>              decode an id or a tag into words (offline)
  isnad.py id --module M [--name N ...]         the id lines of a module's theorems (needs a built tree: lake build tengoku-isnad)
  isnad.py waypoints --module M                 the waypoints of each theorem: the ids of the statements of the `have`s of its proof (unused ones dropped first)
  isnad.py deps --module M [--ids-stdin]         the direct dependencies of each theorem's proof, and the hash of their statement ids (docs/isnad.md, "Dependencies")
  isnad.py verify '<tag line>' --module M --name N      recompute and compare id, shape and vocab of one theorem
  isnad.py tag --module M [--write]             write each theorem's tag into its source file (a dry run without --write; docs/isnad.md, "The tagger")
  isnad.py strip PATH... [--write]              take the tags out again
  isnad.py check-tags --module M...             every taggable theorem of these modules carries exactly the tag the build computes, and no other tag is there (the merge queue, for a tag PR)
  isnad.py tagtest                              the tagger on a real compile: tag, tag again, strip; every identity unchanged (CI)
  isnad.py selftest                             the golden ids of the Lean core theorems (any Lean install gives the same bytes)
  isnad.py laws [--emit]                        the laws of the recipe (renaming changes nothing, a different statement does) on real
                                                elaborated statements, with plain Lean: no Mathlib, no tree; --emit prints the Lean script

The id of a theorem: <kind>.<hyps>h<vars>v.s<log2 nodes>.<sha256(canonical)[:12]>. A tag line (the last line of a docstring):
@isnad1 id=<id> from=<seed|translated|novel> src=<0|-|hex12> shape=<8hex> vocab=<8hex>
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Iterable, Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "ci"))
import _memgate  # noqa: E402  (memory-heavy processes start only when the runner has memory for them, scripts/ci/_memgate.py)
from _git import module_stem  # noqa: E402  (the one rule for module names and files, scripts/ci/_git.py)

ROOT = Path(__file__).resolve().parent.parent
VERSION = "1"
EXE = ".lake/build/bin/tengoku-isnad"
TAG_PREFIX = "@isnad"  # a tag line starts with it, followed by the format version
GOLDEN = ROOT / "tools" / "isnad" / "golden.tsv"
LAWS = ROOT / "tools" / "isnad" / "laws_body.lean"
LEAN_SOURCE = ROOT / "TengokuIsnad.lean"
FROM = ("seed", "translated", "novel")
KINDS = {
    "eq": "an equation (=)",
    "le": "an inequality (≤ or ≥)",
    "lt": "a strict inequality (< or >)",
    "ne": "a disequality (≠)",
    "iff": "an equivalence (↔)",
    "ex": "an existence (∃)",
    "and": "a conjunction (∧)",
    "or": "a disjunction (∨)",
    "not": "a negation (¬)",
    "var": "a bound variable (a statement about a proposition given as a variable)",
    "sort": "a type, not a proposition",
    "other": "something else",
}
ID_RE = re.compile(r"(?P<kind>[a-z0-9]{1,8})\.(?P<hyps>\d+)h(?P<vars>\d+)v\.s(?P<size>\d+)\.(?P<sig>[0-9a-f]{12})")
FIELDS = ("id", "from", "src", "shape", "vocab")
HEX = re.compile(r"[0-9a-f]+")


def sha(text: str, n: int) -> str:
    """The first n hex digits of the sha256 of the text (UTF-8)."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:n]


def size_class(nodes: int) -> int:
    """floor(log2 nodes): `s4` is 16 to 31 expression nodes."""
    return max(nodes, 1).bit_length() - 1


class Record:
    """One line of `tengoku-isnad`: a theorem, with the hashes of its canonical strings. The strings are hashed as the line is read and not kept: the canonical
    form of a large elaborated statement runs to megabytes, and a sweep part that kept every one of them held them all in this process (2026-12-07, the 400-module
    NavierStokesEuler part: this process grew to 14 GB, the runner filled its 40 GB of swap and was shut down)."""

    __slots__ = ("name", "module", "kind", "hyps", "vars", "nodes", "id", "shape", "vocab")

    def __init__(self, line: str):
        parts = line.rstrip("\n").split("\t")
        if len(parts) != 10 or parts[0] != f"isnad{VERSION}":
            raise ValueError(f"not an isnad{VERSION} record: {line[:80]!r}")
        self.name, self.module, self.kind = parts[1], parts[2], parts[3]
        self.hyps, self.vars, self.nodes = int(parts[4]), int(parts[5]), int(parts[6])
        self.id = f"{self.kind}.{self.hyps}h{self.vars}v.s{size_class(self.nodes)}.{sha(parts[7], 12)}"
        self.shape = sha(parts[8], 8)
        self.vocab = sha(parts[9], 8)


def split_tag(line: str) -> dict[str, str]:
    """The `key=value` fields of a tag line and its `version`: the line is split on single spaces, not matched by a pattern (a pattern with nested repetition
    backtracks exponentially on a crafted line: sixty characters in a docstring would hang the tool). Anything that is not exactly one line of printable
    ASCII, one space between tokens, `@isnad<digits>` first and distinct known `key=value` pairs after it is refused."""
    text = line.strip()
    if not text.isascii() or not text.isprintable():
        raise ValueError(f"not an isnad tag: {text[:80]!r}")
    head, *pairs = text.split(" ")
    if not (head.startswith(TAG_PREFIX) and head[len(TAG_PREFIX) :].isdigit()) or "" in pairs:
        raise ValueError(f"not an isnad tag: {text[:80]!r}")
    version = head[len(TAG_PREFIX) :]
    if version != VERSION:
        raise ValueError(f"isnad format {version} is not implemented here (this tool is format {VERSION}): its recipe is not known")
    out = {"version": version}
    for pair in pairs:
        key, eq, value = pair.partition("=")
        if not eq or not value or key not in FIELDS:
            raise ValueError(f"a tag has exactly the fields {', '.join(FIELDS)}, as key=value: {pair[:40]!r}")
        if key in out:
            raise ValueError(f"field {key} twice")
        out[key] = value
    missing = [f for f in FIELDS if f not in out]
    if missing:
        raise ValueError(f"a tag has exactly the fields {', '.join(FIELDS)} (missing {missing})")
    return out


def check_values(out: dict[str, str]) -> None:
    """The values of a split tag: the id's shape, `from`, `src`, and the two 8-digit hashes, and `from` with `src` as one claim."""
    if not ID_RE.fullmatch(out["id"]):
        raise ValueError(f"malformed id {out['id']!r}")
    if out["from"] not in FROM:
        raise ValueError(f"from= is one of {', '.join(FROM)}")
    if out["src"] not in ("0", "-") and not (len(out["src"]) == 12 and HEX.fullmatch(out["src"])):
        raise ValueError("src= is 0, - or 12 hex digits")
    for f in ("shape", "vocab"):
        if not (len(out[f]) == 8 and HEX.fullmatch(out[f])):
            raise ValueError(f"{f}= is 8 hex digits")
    # from= and src= are one claim: only a translation has a source side (`-`: not available, or its 12-digit sig); seed and novel content has none
    if (out["from"] == "translated") == (out["src"] == "0"):
        raise ValueError("from=translated needs src=- or a 12-digit source id; from=seed and from=novel need src=0")


def parse_tag(line: str) -> dict[str, str]:
    """The fields of a tag line, with `version`. Raises ValueError for anything that is not exactly one well-formed tag."""
    out = split_tag(line)
    check_values(out)
    return out


def format_tag(rec: Record, origin: str, src: str | None = None) -> str:
    """The tag line of a theorem. `src` defaults by origin: `0` for seed and novel content, `-` (source side not available) for a translation."""
    if origin not in FROM:
        raise ValueError(f"from= is one of {', '.join(FROM)}")
    if src is None:
        src = "-" if origin == "translated" else "0"
    line = f"{TAG_PREFIX}{VERSION} id={rec.id} from={origin} src={src} shape={rec.shape} vocab={rec.vocab}"
    parse_tag(line)  # never write a tag that the reader would refuse
    return line


def explain_id(ident: str) -> str:
    m = ID_RE.fullmatch(ident)
    if not m:
        raise ValueError(f"not an isnad id: {ident!r}")
    size = int(m.group("size"))
    kind = m.group("kind")
    what = KINDS.get(kind, f"a statement whose conclusion is `{kind}…` (the last part of the head constant, shortened)")
    h, v = int(m.group("hyps")), int(m.group("vars"))
    return (
        f"concludes {what}; {h} hypothes{'is' if h == 1 else 'es'} and {v} variable{'' if v == 1 else 's'} "
        f"(typeclass binders are not counted); the statement has {2**size} to {2 ** (size + 1) - 1} expression nodes; "
        f"identity {m.group('sig')} = the first 12 hex digits of the sha256 of its canonical elaborated form"
    )


def explain_tag(line: str) -> str:
    t = parse_tag(line)
    src = {"0": "not a translation", "-": "a translation whose source side is not available"}.get(
        t["src"],
        f"a translation; the source statement's identity is {t['src']}"
        + (" (the same as this one: the statement was kept exactly)" if t["src"] == t["id"].rsplit(".", 1)[1] else ""),
    )
    origin = {
        "seed": "seeded upstream code (Tengoku/Seed)",
        "translated": "a verified translation of another library",
        "novel": "new content written for Tengoku",
    }[t["from"]]
    return (
        f"isnad format {t['version']}. This theorem {explain_id(t['id'])}.\n"
        f"  from={t['from']}: {origin}\n  src={t['src']}: {src}\n"
        f"  shape={t['shape']}: the pattern with every constant replaced by its order of first appearance; the same shape is the same statement over different objects\n"
        f"  vocab={t['vocab']}: the set of constants mentioned, without the logical connectives; the same vocab is the same objects arranged differently"
    )


OUTPUT = threading.local()  # what the calls of this thread read from `tengoku-isnad`: `bytes`, and `longest` (one line); a batch prints them when it ends (see facts)


def clean_str(value: str) -> str:
    """`value` rebuilt from its code points so taint analysis sees no command-line slice after validation (see lean_name, exe_path)."""
    return "".join(chr(ord(c)) for c in value)


def exe_path(exe: str | None) -> str:
    """The executable passed to `lake env`: `EXE` by default, never an option (a leading `-`) or a control character."""
    if exe is None:
        return EXE
    if not exe or exe.startswith("-") or any(c in exe for c in "\0\r\n"):
        sys.exit(f"isnad: {exe!r} is not an executable path: not passed to lake env")
    return clean_str(exe)


def stream_exe_lines(args: list[str], exe: str | None = None, cwd: Path = ROOT, extra_path: Path | None = None) -> Iterator[str]:
    """The non-empty output lines of `tengoku-isnad`, one at a time as it writes them; `extra_path` is a directory of compiled modules that its imports may name
    (added to the tree's LEAN_PATH). The output is never held whole: a batch of large statements writes gigabytes (12.3 GB from one batch of 25 NavierStokesEuler
    modules on 2026-12-07, its longest line 611 MB), and holding it (then its text, then its lines) is what filled the runner (see Record). One line is held at a
    time, so the longest line bounds what this process needs (2.7 GB at most on that run). A line ends at a newline only."""
    cmd = ["lake", "env", exe_path(exe), *(clean_str(a) for a in args)]
    env = None
    if extra_path is not None:
        cur = os.environ.get("LEAN_PATH", "")
        env = {**os.environ, "LEAN_PATH": f"{extra_path}{os.pathsep}{cur}" if cur else str(extra_path)}
    wrote, last = False, ""
    with tempfile.TemporaryFile() as err:  # a file, not a pipe: a full stderr pipe would stop the program while this reads its stdout
        with subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=err) as p:
            assert p.stdout is not None
            for raw in p.stdout:  # bytes, split at b"\n" only
                OUTPUT.bytes = getattr(OUTPUT, "bytes", 0) + len(raw)
                OUTPUT.longest = max(getattr(OUTPUT, "longest", 0), len(raw))
                ln = raw.decode("utf-8").rstrip("\r\n")
                if ln.strip():
                    wrote, last = True, ln[-400:]
                    yield ln
            rc = p.wait()
        if rc not in (0, 1) or (rc == 1 and not wrote):
            err.seek(0)
            said = err.read().decode("utf-8", "replace").strip()[-400:]
            sys.exit(f"{' '.join(cmd)}: {said or last.strip()}\n(build it first: lake build tengoku-isnad)")


def run_exe_lines(args: list[str], exe: str | None = None, cwd: Path = ROOT, extra_path: Path | None = None) -> list[str]:
    """The non-empty output lines of `tengoku-isnad` (see stream_exe_lines)."""
    return list(stream_exe_lines(args, exe, cwd, extra_path))


def run_exe(args: list[str], exe: str | None = None, cwd: Path = ROOT, extra_path: Path | None = None) -> list[Record]:
    """The records `tengoku-isnad` writes, each made as its line arrives: only the hashes stay (see Record)."""
    return [Record(ln) for ln in stream_exe_lines(args, exe, cwd, extra_path)]


BATCH = 25  # modules per `tengoku-isnad` process (see facts)
JOBS = 3  # batches of one part run at a time at most, while the runner has memory for them (see facts)


ARGUMENT = re.compile(
    r"(?:[^\W\d]|«)[\w.«»'!?\u2100-\u214f\u2080-\u209c-]*"
)  # a letter (Greek and other scripts too), `_` or «, then word characters, dots, guillemets, primes, subscripts


def lean_name(arg: str) -> str:
    """A module or theorem name goes to `tengoku-isnad` as a command-line argument: it is a Lean name (it never starts with a dash, so it cannot be taken for an option, and
    holds no space or shell character), or the run stops. What comes back is the name as the pattern matched it: the callers use that, not the argument."""
    match = ARGUMENT.fullmatch(arg)
    if match is None:
        sys.exit(f"isnad: {arg!r} is not a Lean module or theorem name: not passed to tengoku-isnad")
    return clean_str(match.group(0))


def facts(
    modules: list[str], names: list[str], exe: str | None, batch: int = BATCH, exact: bool = False, jobs: int = 1
) -> tuple[list[Record], list[str]]:
    """The records and the range lines of the modules, from one `tengoku-isnad` process per `batch` modules (all of them in one process when batch < 1). One
    process over a whole 400-module tag part held the import closure and the analysis of every module, and the hosted runner was shut down for memory (exit 143,
    'The runner has received a shutdown signal': three tag runs on 2026-10-15/16); a batch frees it before the next.
    `--module` selects by prefix: a module `A.B` selects the theorems of `A.B.C` too. A library that has a file `A/B.lean` that only imports the files of the
    directory `A/B/` (derived-alg-geo-lean part 2, 3 Nov 2026: `CentralCharge/Exponential.lean` beside four modules in `Exponential/`) makes the batch that lists `A.B`
    report the theorems of `A.B.C` as well as the batch that lists `A.B.C`: each of them came twice, was skipped as "the same name for two theorems of the module", and the
    module came out untagged and refused. With `exact`, a batch keeps only the theorems of the modules it lists: every theorem comes from one batch, the one that lists its module.
    The batches are independent processes (each imports only its own modules' environment), so up to `jobs` of them run at a time: on a 4-core hosted runner the 214 modules of a
    part took 18 minutes one batch after the other. A batch starts beside others only when the runner has memory for it (scripts/ci/_memgate.py), and each start is
    printed to stderr with the memory it saw, and each end with its time and the size of its output: a runner that is lost leaves that much in the live log. What comes
    back is in the order of the batches whatever the order they finish in, so a run with `jobs` is the run without it."""
    modules = [lean_name(m) for m in modules]
    names = [lean_name(n) for n in names]
    size = batch if batch > 0 else max(len(modules), 1)
    recs: list[Record] = []
    ranges: list[str] = []

    def one(part: list[str]) -> tuple[list[Record], list[str]]:
        args = [x for m in part for x in ("--module", m)] + [x for n in names for x in ("--name", n)]
        got, lines = run_exe(args, exe), run_exe_lines(["--ranges", *args], exe)
        if exact:
            listed = set(part)
            got = [r for r in got if r.module in listed]
            lines = [ln for ln in lines if parse_range_line(ln)[1] in listed]
        return got, lines

    parts = [modules[i : i + size] for i in range(0, len(modules), size)]
    if jobs > 1 and len(parts) > 1:
        gate = _memgate.Gate(jobs)

        def gated(item: tuple[int, list[str]]) -> tuple[list[Record], list[str]]:
            i, part = item
            label = f"isnad: batch {i + 1}/{len(parts)} ({len(part)} modules)"
            with gate.slot(label):
                OUTPUT.bytes = OUTPUT.longest = 0
                start = time.monotonic()
                got = one(part)
                print(
                    f"{label} ends after {time.monotonic() - start:.0f} s: {len(got[0])} records, {OUTPUT.bytes / 2**20:.1f} MB of output, the longest line {OUTPUT.longest / 2**20:.1f} MB",
                    file=sys.stderr,
                    flush=True,
                )
                return got

        with ThreadPoolExecutor(max_workers=min(jobs, len(parts))) as pool:
            done = list(pool.map(gated, enumerate(parts)))  # in the order of `parts`; a batch that stops the run raises here
    else:
        done = [one(part) for part in parts]
    for got, lines in done:
        recs += got
        ranges += lines
    if exact:
        # a theorem that another module of the batch's environment declares too (the same name and type, which Lean accepts for two theorems) belongs there in that
        # environment: the module that holds the copy comes out without that record (grothendieck-riemann-roch part 1, 3 Nov 2026: `Chow/ReesDepth.lean` carries three theorems
        # the tree's Seed has too, and the lane refused the PR). A record is the theorem as its module's own imports see it, so a module whose source declares a theorem that
        # has no record in its batch is asked again alone, and what that gives replaces what the batch gave for the module (the module's other records are the same in both).
        have: dict[str, set[str]] = {}
        for r in recs:
            have.setdefault(r.module, set()).add(r.name.split(".")[-1])
        for m in modules:
            if not declared_theorem_names(m) - have.get(m, set()):
                continue
            args = ["--module", m] + [x for n in names for x in ("--name", n)]
            alone = [r for r in run_exe(args, exe) if r.module == m]
            alone_lines = [ln for ln in run_exe_lines(["--ranges", *args], exe) if parse_range_line(ln)[1] == m]
            recs = [r for r in recs if r.module != m] + alone
            ranges = [ln for ln in ranges if parse_range_line(ln)[1] != m] + alone_lines
    return recs, ranges


# a theorem or lemma command the tagger's Lean side can record: not private (its name is internal) and with the modifiers Lean knows (`public` of the module system too)
THEOREM_NAME = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:public|protected|noncomputable|nonrec)[ \t]+)*(?:theorem|lemma)[ \t]+([^\s:({\[]+)", re.M
)


def declared_theorem_names(module: str, root: Path = ROOT) -> set[str]:
    """The last components of the names of the theorems and lemmas the module's source declares, without the names the tagger's Lean side leaves out (generated and
    internal ones: `eq_*`, `proof_*`, `match_*`, `sizeOf_*`, `injEq`, a `_` prefix). A text check: it only decides whether to ask the Lean side about the module again."""
    path = module_file(module, root)
    if not path.is_file():
        return set()
    names = {n.strip("«»").split(".")[-1] for n in THEOREM_NAME.findall(read_source(path))}
    return {n for n in names if n and not n.startswith(("_", "eq_", "proof_", "match_", "sizeOf_")) and n != "injEq"}


def golden() -> list[tuple[str, str, str, str]]:
    """(import module, theorem, expected id, expected shape+vocab) rows of tools/isnad/golden.tsv."""
    rows = []
    for ln in GOLDEN.read_text().splitlines():
        if ln.strip() and not ln.startswith("#"):
            mod, name, ident, sv = ln.split("\t")
            rows.append((mod, name, ident, sv))
    return rows


def selftest(exe: str | None = None) -> int:
    bad = 0
    rows = golden()
    for mod, name, ident, sv in rows:
        recs = run_exe(["--import", mod, "--module", mod, "--name", name], exe)
        got = next((r for r in recs if r.name == name), None)
        want = f"{ident} {sv}"
        have = f"{got.id} {got.shape}.{got.vocab}" if got else "missing"
        if have != want:
            bad += 1
            print(f"FAIL {name}: expected {want}, got {have}")
    print(
        f"isnad selftest: {len(rows) - bad}/{len(rows)} golden ids reproduced"
        + ("" if not bad else " — the recipe or the toolchain changed")
    )
    return 1 if bad else 0


def laws_script() -> str:
    """The Lean script of the laws: the canonicaliser's own code (the CANON block of TengokuIsnad.lean, one source of truth) and the laws."""
    src = LEAN_SOURCE.read_text(encoding="utf-8")
    block = src[src.index("-- BEGIN CANON") : src.index("-- END CANON")]
    return "import Lean\nopen Lean\n\nnamespace Isnad\n" + block + "end Isnad\n\n" + LAWS.read_text(encoding="utf-8")


def run_laws() -> int:
    """The laws, with plain Lean: the script goes in through stdin, so there is no file and no path to name."""
    r = subprocess.run(["lake", "env", "lean", "--stdin"], input=laws_script(), cwd=ROOT, capture_output=True, text=True, check=False)
    print((r.stdout + r.stderr).strip())
    return 0 if r.returncode == 0 and "isnad laws:" in r.stdout + r.stderr else 1


RANGE_TAG = "isnad1-range"
Range = tuple[int, int, int, int]


def parse_range_line(line: str) -> tuple[str, str, Range, Range]:
    """`isnad1-range <name> <module> <l:c> <l:c> <l:c> <l:c>` (`tengoku-isnad --ranges`) as (name, module, command range, name range)."""
    parts = line.rstrip("\n").split("\t")
    if len(parts) != 7 or parts[0] != RANGE_TAG:
        raise ValueError(f"not an {RANGE_TAG} line: {line[:80]!r}")

    def pos(a: str, b: str) -> Range:
        (l1, c1), (l2, c2) = a.split(":"), b.split(":")
        return int(l1), int(c1), int(l2), int(c2)

    return parts[1], parts[2], pos(parts[3], parts[4]), pos(parts[5], parts[6])


def origin_of(module: str) -> str:
    """Where a module's theorems come from: the seed (Mathlib, Batteries, …), CompeteMath's own (Native, and the studied theorems of Leak runs), or a
    translation (every library under Tengoku/)."""
    for prefix, origin in (("Tengoku.Seed", "seed"), ("Tengoku.Native", "novel"), ("Tengoku.Studied", "novel")):
        if module == prefix or module.startswith(prefix + "."):
            return origin
    return "translated"


MODULE = re.compile(r"(?:«[^»]+»|[^.«»]+)(?:\.(?:«[^»]+»|[^.«»]+))*")  # components, none empty, a guillemet only around a whole one


def module_file(module: str, root: Path = ROOT) -> Path:
    """The file of a module under root, the module as Lean spells it (`_git.module_stem`): `Tengoku.Lib.«2d»` is Tengoku/Lib/2d.lean, `Tengoku.Tao.«1102.4662»`
    Tengoku/Tao/1102.4662.lean (a dot inside guillemets is part of the component). A module name arrives on the command line, so one that could leave root is
    refused: an empty component (`.etc.passwd` would become the absolute path /etc/passwd.lean; `«»`), `«.»` or `«..»`, a slash or a backslash, a NUL."""
    if not MODULE.fullmatch(module) or any(c in module for c in "/\\\0"):
        raise ValueError(f"not a module name: {module!r}")
    parts = module_stem(module).split("/")
    if any(p in (".", "..") for p in parts):
        raise ValueError(f"not a module name: {module!r}")
    return root.joinpath(*parts[:-1], parts[-1] + ".lean")


def _tagger():
    """scripts/isnad_tag.py (imported on use: the identity commands do not need it)."""
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import isnad_tag

    return isnad_tag


def read_source(path: Path) -> str:
    return path.read_bytes().decode("utf-8")  # bytes: a CRLF file must stay visible as one, not be turned into LF by a text read


def plan_tags(recs: list[Record], ranges: list[str], origin: str | None = None, src: str | None = None):
    """Per module, the items to tag (record joined to range by module and name), and (name, reason) for what cannot be: a name two theorems share, a record Lean gave no range."""
    tg = _tagger()
    where: dict[tuple[str, str], list[tuple[Range, Range]]] = {}
    for ln in ranges:
        name, module, rng, sel = parse_range_line(ln)
        where.setdefault((module, name), []).append((rng, sel))
    seen: dict[tuple[str, str], int] = {}
    for r in recs:
        seen[(r.module, r.name)] = seen.get((r.module, r.name), 0) + 1
    plan: dict[str, list] = {}
    skipped: list[tuple[str, str]] = []
    for r in recs:
        key = (r.module, r.name)
        if seen[key] > 1 or len(where.get(key, [])) > 1:
            skipped.append((r.name, "the same name for two theorems of the module"))
        elif key not in where:
            skipped.append((r.name, "Lean recorded no position for it"))
        else:
            rng, sel = where[key][0]
            plan.setdefault(r.module, []).append(tg.Item(r.name, rng, sel, format_tag(r, origin or origin_of(r.module), src)))
    return plan, skipped


def tag_files(plan: dict[str, list], root: Path, write: bool) -> tuple[dict[str, int], list[tuple[str, str]]]:
    """Tag each module's file; a result that is not equivalent to what was there is never written. Returns the counts and the (name or file, reason) skipped."""
    tg = _tagger()
    total = {"added": 0, "replaced": 0, "same": 0, "created": 0}
    skipped: list[tuple[str, str]] = []
    for module, items in sorted(plan.items()):
        path = module_file(module, root)
        if not path.is_file():
            skipped += [(it.name, f"{path} does not exist") for it in items]
            continue
        old = read_source(path)
        new, counts, why = tg.tag_text(old, items)
        skipped += why
        if not tg.equivalent(old, new):
            skipped.append((str(path), "tagging would change more than tags: left alone"))
            continue
        for k, v in counts.items():
            total[k] += v
        if write and new != old:
            path.write_bytes(new.encode("utf-8"))
    return total, skipped


def strip_files(paths: list[Path], write: bool) -> int:
    """Take the tags out of these files (a directory: its *.lean files); returns how many files had any."""
    tg = _tagger()
    files = [f for p in paths for f in (sorted(p.rglob("*.lean")) if p.is_dir() else [p])]
    changed = 0
    for f in files:
        old = read_source(f)
        new = tg.strip_text(old)
        if new != old:
            changed += 1
            if write:
                f.write_bytes(new.encode("utf-8"))
    return changed


TAGGER_DIR = ROOT / "tools" / "isnad" / "tagger"
FIXTURE_MODULE = "IsnadFixture"
# the fixture's theorems the tagger must leave alone, each for a reason of its own: `ext` makes two theorems nobody wrote, a structure's fields are theorems whose
# range is only their name (one of them behind `protected`, one with a docstring of its own)
FIXTURE_NOT_TAGGED = {"Fx.Pt.ext", "Fx.Pt.ext_iff", "Fx.Cancel.left_zero", "Fx.Cancel.right_zero", "Fx.Cancel.both"}
FIXTURE_NO_RANGE = {"Fx.Pt.mk.inj"}  # a theorem `structure` generates and Lean gives no position


def compile_fixture(d: Path) -> None:
    """Compile `d/IsnadFixture.lean` to an olean next to it (the module name comes from the path under --root), with the tree's toolchain."""
    r = subprocess.run(
        ["lake", "env", "lean", f"--root={d}", "-o", str(d / f"{FIXTURE_MODULE}.olean"), str(d / f"{FIXTURE_MODULE}.lean")],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if r.returncode != 0:
        sys.exit(f"the fixture does not compile:\n{(r.stdout + r.stderr)[-800:]}")


def fixture_facts(d: Path, exe: str | None) -> tuple[list[Record], list[str]]:
    args = ["--import", FIXTURE_MODULE, "--module", FIXTURE_MODULE]
    return run_exe(args, exe, extra_path=d), run_exe_lines(["--ranges", *args], exe, extra_path=d)


# what `tengoku-isnad --deps` must say for the fixture's theorems that have a `where` lemma (a theorem depends on exactly its own lemma)
FIXTURE_DEPS = {"Fx.with_where": ["Fx.with_where.aux"], "Fx.with_where_nodoc": ["Fx.with_where_nodoc.aux2"]}


def fixture_deps(d: Path, exe: str | None) -> dict[str, list[str]]:
    """The `where`-lemma theorems of the compiled fixture, with their direct dependencies."""
    lines = run_exe_lines(["--deps", "--import", FIXTURE_MODULE, "--module", FIXTURE_MODULE], exe, extra_path=d)
    got = {n: ds for n, _, ds in map(parse_deps_line, lines)}
    return {n: got.get(n, []) for n in FIXTURE_DEPS}


WAYPOINTS_MODULE = "IsnadWaypoints"


def waypoints_ok(d: Path, exe: str | None) -> bool:
    """tools/isnad/tagger/Waypoints.lean on a real compile: padding a proof with an unused `have`, or reordering its `have`s, changes no waypoint; a proof without `have`s has none; a `have` inside an
    induction is closed over its variables (one waypoint)."""
    shutil.copyfile(TAGGER_DIR / "Waypoints.lean", d / f"{WAYPOINTS_MODULE}.lean")
    r = subprocess.run(
        ["lake", "env", "lean", f"--root={d}", "-o", str(d / f"{WAYPOINTS_MODULE}.olean"), str(d / f"{WAYPOINTS_MODULE}.lean")],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )  # fmt: skip
    if r.returncode != 0:
        sys.exit(f"the waypoints fixture does not compile:\n{(r.stdout + r.stderr)[-800:]}")
    got = waypoint_sets(run_exe_lines(["--haves", "--import", WAYPOINTS_MODULE, "--module", WAYPOINTS_MODULE], exe, extra_path=d))
    w = {n.split(".")[-1]: ids for n, ids in got.items()}
    return (
        len(w.get("two_haves", [])) == 2
        and w.get("padded") == w.get("two_haves") == w.get("reordered")
        and "none_here" not in w
        and len(w.get("with_local", [])) == 1
        and len(w.get("with_let", [])) == 1
        and w["with_let"][0].startswith("eq.0h1v.")  # closed over n alone: the let variable is reduced away, not left free
    )


def core_deps_ok(exe: str | None) -> bool:
    """A structural-recursion proof of Lean's core, whose lemma uses sit behind the elaborator's auxiliary `_f` definition: `Nat.add_comm` must depend on `Nat.succ_add` and `Nat.zero_add`."""
    lines = run_exe_lines(["--deps", "--import", "Init.Data.Nat.Basic", "--module", "Init.Data.Nat.Basic", "--name", "Nat.add_comm"], exe)
    got = {n: ds for n, _, ds in map(parse_deps_line, lines)}
    return {"Nat.succ_add", "Nat.zero_add"} <= set(got.get("Nat.add_comm", []))


def identities(recs: list[Record]) -> dict[str, tuple[str, str, str]]:
    return {r.name: (r.id, r.shape, r.vocab) for r in recs}


def range_differences(fresh: dict[str, list], pinned: dict[str, list]) -> list[str]:
    """For each name whose ranges Lean and ranges.json do not agree on, one line with both (`none` where one has no entry): what to pin after a change to the fixture."""

    def shown(v: list | None) -> str:
        return json.dumps({"range": v[0], "sel": v[1]}) if v is not None else "none"

    return [
        f"ranges: {n}: Lean {shown(fresh.get(n))}; pinned {shown(pinned.get(n))}"
        for n in sorted(set(fresh) | set(pinned))
        if fresh.get(n) != pinned.get(n)
    ]


def tagtest(exe: str | None = None) -> int:
    """The tagger on a real compile (CI, job isnad): Lean's ranges for the fixture are the ones the repository pins; tagging, tagging again and stripping each
    leave every theorem's identity as it was (the statements are compiled again after each step); the second tag is a no-op; the stripped file is equivalent to the
    original. Anything else is a bug in the tagger or in the ranges, and the first one found is reported."""
    tg = _tagger()
    original = read_source(TAGGER_DIR / "Fixture.lean")
    pinned = json.loads((TAGGER_DIR / "ranges.json").read_text(encoding="utf-8"))
    problems: list[str] = []
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        path = d / f"{FIXTURE_MODULE}.lean"
        shutil.copyfile(TAGGER_DIR / "Fixture.lean", path)  # the fixture's own bytes (`original` is the same text, read as bytes above)
        compile_fixture(d)
        recs, ranges = fixture_facts(d, exe)
        fresh = {name: [list(r), list(s)] for name, _, r, s in map(parse_range_line, ranges)}
        want = {n: [v["range"], v["sel"]] for n, v in pinned.items()}
        if fresh != want:
            problems.append("Lean's ranges for the fixture are not the ones in tools/isnad/tagger/ranges.json")
            # what Lean says, to pin after a change to the fixture (the job's log is the only place a fresh compile is seen)
            for line in range_differences(fresh, want):
                print(line)
        before = identities(recs)

        plan, skipped = plan_tags(recs, ranges, "seed")
        counts, more = tag_files(plan, d, write=True)
        tagged = read_source(path)
        wanted = len(pinned) - len(FIXTURE_NOT_TAGGED)
        if {n for n, _ in skipped + more} != FIXTURE_NOT_TAGGED | FIXTURE_NO_RANGE or counts["added"] + counts["replaced"] + counts[
            "created"
        ] != wanted:
            problems.append(f"tagging did not tag exactly the {wanted} theorems it should: {counts}, skipped {skipped + more}")
        if tagged.count(TAG_PREFIX + VERSION + " id=") != wanted or not tg.equivalent(original, tagged):
            problems.append("the tagged file is not the original plus tags")
        compile_fixture(d)
        recs2, ranges2 = fixture_facts(d, exe)
        if fixture_deps(d, exe) != FIXTURE_DEPS:
            problems.append(
                f"the direct dependencies of the fixture's `where` theorems are not exactly their lemmas: {fixture_deps(d, exe)}"
            )
        if not waypoints_ok(d, exe):
            problems.append("the waypoints of the fixture proofs are not what the padding, reordering and closing rules say")
        if not core_deps_ok(exe):
            problems.append(
                "the dependencies of Nat.add_comm (structural recursion) do not name the lemmas behind its auxiliary definition"
            )
        if identities(recs2) != before:
            problems.append("tagging changed the identity of a theorem")
        tag_of = {r.name: format_tag(r, "seed") for r in recs2}
        if any(tag_of[n] not in tagged for n in before if n not in FIXTURE_NOT_TAGGED | FIXTURE_NO_RANGE):
            problems.append("a tag in the file is not the one recomputed from the compiled statement")

        plan2, _ = plan_tags(recs2, ranges2, "seed")
        counts2, _ = tag_files(plan2, d, write=True)
        if read_source(path) != tagged or counts2["same"] != wanted:
            problems.append(f"tagging a tagged file is not a no-op: {counts2}")

        strip_files([d], write=True)
        stripped = read_source(path)
        if "@isnad" in stripped or not tg.equivalent(original, stripped):
            problems.append("the stripped file is not the original")
        compile_fixture(d)
        if identities(fixture_facts(d, exe)[0]) != before:
            problems.append("stripping changed the identity of a theorem")
    for msg in problems:
        print(f"FAIL {msg}")
    print(
        f"isnad tagtest: {wanted} theorems tagged, tagged again, stripped"
        + (" — all as expected" if not problems else f" — {len(problems)} problem(s)")
    )
    return 1 if problems else 0


def cmd_tag(a: argparse.Namespace) -> int:
    recs, ranges = facts(a.module, a.name, a.exe, a.batch, exact=True, jobs=a.jobs)
    plan, skipped = plan_tags(recs, ranges, a.origin, a.src)
    counts, more = tag_files(plan, ROOT, a.write)
    for name, why in skipped + more:
        print(f"skipped {name}: {why}")
    print(
        f"isnad tag: {counts['added']} added, {counts['replaced']} replaced, {counts['same']} already right, {counts['created']} docstrings created; {len(skipped + more)} skipped"
    )
    print("" if a.write else "dry run: nothing written (add --write)")
    return 0


def tag_lines_of(text: str) -> int:
    """How many tag lines the docstrings of this source hold."""
    tg = _tagger()
    return sum(1 for kind, a, b in tg.scan(text) if kind == "doc" for ln in text[a + 3 : b - 2].split("\n") if tg.TAG_LINE.match(ln))


def module_tag_lines(module: str, root: Path) -> int:
    """The tag lines in one module's docstrings (0 when the file is missing)."""
    path = module_file(module, root)
    return tag_lines_of(read_source(path)) if path.is_file() else 0


def modules_with_odd_tag_counts(modules: list[str], plan: dict, root: Path) -> list[str]:
    """The modules whose tag lines differ from the theorems that carry the right tag, each as 'Module (N tag line(s), M theorem(s) right)'. A part is hundreds of
    modules and the run that finds a mismatch takes two hours (2026-10-11: 4880 tag lines, 4881 right, in 365 modules, no module named), so say WHERE."""
    odd = []
    for m in modules:
        here = module_tag_lines(m, root)
        right = tag_files({m: plan[m]}, root, write=False)[0]["same"] if m in plan else 0
        if here != right:
            odd.append(f"{m} ({here} tag line(s), {right} theorem(s) right)")
    return odd


def where_clause(odd: list[str], shown: int = 8) -> str:
    """' — in A, B, … and N more' for the modules `modules_with_odd_tag_counts` found, or nothing when it found none."""
    if not odd:
        return ""
    return f" — in {', '.join(odd[:shown])}" + (f" and {len(odd) - shown} more" if len(odd) > shown else "")


def check_tags(recs: list[Record], ranges: list[str], modules: list[str], root: Path) -> tuple[list[str], str]:
    """A tag PR's modules, as built: tagging them again must change nothing (every taggable theorem has exactly the tag the build computes: none missing, none
    stale, no docstring to create) and no tag may be there that belongs to no theorem. Returns (problems, a summary line)."""
    plan, skipped = plan_tags(recs, ranges)
    # only the modules this PR carries are checked: the tag lines are counted in them, so the theorems that carry the right tag are counted in them too. The records can name a module
    # the PR does not carry; counting those made the sweep of 2026-10-12 fail after two hours with 4,880 tag lines against 4,881 right tags and no module odd
    outside = {m: v for m, v in plan.items() if m not in set(modules)}
    plan = {m: v for m, v in plan.items() if m in set(modules)}
    counts, more = tag_files(plan, root, write=False)
    present = sum(module_tag_lines(m, root) for m in modules)
    problems = [
        f"{counts[k]} theorem(s) {why}"
        for k, why in (
            ("added", "have no tag"),
            ("replaced", "have a tag that is not the one the build computes"),
            ("created", "have no docstring to carry one"),
        )
        if counts[k]
    ]
    # what the tagger leaves alone by rule (a structure's field, a generated twin: `tag_text` says why) is not a problem; a module that is missing, or a result that would
    # change more than tags, is
    refused = [(name, why) for name, why in more if why.endswith("does not exist") or why.startswith("tagging would change more than tags")]
    problems += [f"{name}: {why}" for name, why in refused]
    if present != counts["same"]:
        problems.append(
            f"{present} tag line(s) in the docstrings but {counts['same']} theorem(s) carry the right one: a tag belongs to no theorem, or is on a theorem twice"
            + where_clause(modules_with_odd_tag_counts(modules, plan, root))
        )
    by_rule = len(skipped) + len(more) - len(refused)
    ignored = (
        f", {sum(len(v) for v in outside.values())} theorem(s) of {len(outside)} module(s) outside the PR not checked" if outside else ""
    )
    return (
        problems,
        f"{counts['same']} tags right, {by_rule} theorems skipped by rule, {len(recs)} theorems in {len(modules)} modules{ignored}",
    )


def cmd_check_tags(a: argparse.Namespace) -> int:
    recs, ranges = facts(a.module, [], a.exe, a.batch, exact=True, jobs=a.jobs)
    problems, summary = check_tags(recs, ranges, a.module, ROOT)
    if problems:
        print("isnad check-tags: " + "; ".join(problems[:10]) + (f"; and {len(problems) - 10} more" if len(problems) > 10 else ""))
        return 1
    print(f"isnad check-tags ok: {summary}")
    return 0


def cmd_strip(a: argparse.Namespace) -> int:
    n = strip_files([Path(p) for p in a.paths], a.write)
    print(f"isnad strip: tags in {n} file(s)" + ("" if a.write else " (dry run: nothing written; add --write)"))
    return 0


def cmd_id(recs: list[Record]) -> int:
    for r in recs:
        print(f"{r.name}\t{r.id}\tshape={r.shape}\tvocab={r.vocab}")
    return 0


DEPS_TAG = f"isnad{VERSION}-deps"


def parse_deps_line(line: str) -> tuple[str, str, list[str]]:
    """`isnad1-deps <name> <module> <dependency>...` (`tengoku-isnad --deps`) as (name, module, dependency names)."""
    parts = line.rstrip("\n").split("\t")
    if len(parts) < 3 or parts[0] != DEPS_TAG:
        raise ValueError(f"not an {DEPS_TAG} line: {line[:80]!r}")
    return parts[1], parts[2], parts[3:]


def deps_hash(ids: list[str]) -> str:
    """The hash of a set of statement ids: sha256 of the sorted, distinct ids joined by commas, 12 hex digits. It names what a proof leans on directly, by
    statement and not by theorem name, so a rename of a lemma changes nothing and a swap to a lemma with another statement changes it. Not part of any id or tag."""
    return sha(",".join(sorted(set(ids))), 12)


def read_ids(lines) -> dict[str, str]:
    """`name<TAB>id...` lines (what `isnad.py id` prints) as a table name -> id."""
    table: dict[str, str] = {}
    for ln in lines:
        parts = ln.rstrip("\n").split("\t")
        if len(parts) >= 2 and ID_RE.fullmatch(parts[1]):
            table[parts[0]] = parts[1]
    return table


def deps_rows(lines: list[str], ids: dict[str, str]) -> list[tuple[str, str, int, list[str]]]:
    """(name, hash, number of dependencies, dependencies with no id in the table) per theorem. A dependency whose id is not known leaves the hash `-`: a hash of
    part of the set would say two proofs differ, or agree, on what the table does not show."""
    rows = []
    for ln in lines:
        name, _, deps = parse_deps_line(ln)
        missing = [d for d in deps if d not in ids]
        rows.append((name, "-" if missing else deps_hash([ids[d] for d in deps]), len(deps), missing))
    return rows


def cmd_deps(a: argparse.Namespace) -> int:
    args = [x for m in a.module for x in ("--module", lean_name(m))]
    ids = read_ids(sys.stdin if a.ids_stdin else [])
    ids.update({r.name: r.id for r in run_exe(args, a.exe)})  # the theorems of these modules name each other too
    for name, h, n, missing in deps_rows(run_exe_lines(["--deps", *args], a.exe), ids):
        print(f"{name}\t{h}\t{n}\t{','.join(missing)}")
    return 0


HAVE_TAG = f"isnad{VERSION}-have"


def parse_have_line(line: str) -> tuple[str, Record]:
    """`isnad1-have <theorem> ...` (`tengoku-isnad --haves`) as (theorem, the record of the `have`'s statement: its id is the waypoint)."""
    if not line.startswith(HAVE_TAG + "\t"):
        raise ValueError(f"not an {HAVE_TAG} line: {line[:80]!r}")
    rec = Record(f"isnad{VERSION}" + line[len(HAVE_TAG) :])
    return rec.name, rec


def waypoint_sets(lines: Iterable[str]) -> dict[str, list[str]]:
    """theorem -> sorted distinct ids of the statements of its `have`s (a theorem without `have`s is not listed by the Lean side; callers treat it as empty). A
    `have` line carries canonical strings as a record does, so the lines are taken as they come and only the ids kept (see Record)."""
    out: dict[str, set[str]] = {}
    for ln in lines:
        name, rec = parse_have_line(ln)
        out.setdefault(name, set()).add(rec.id)
    return {n: sorted(ids) for n, ids in out.items()}


def cmd_waypoints(a: argparse.Namespace) -> int:
    args = [x for m in a.module for x in ("--module", lean_name(m))]
    for name, ids in sorted(waypoint_sets(stream_exe_lines(["--haves", *args], a.exe)).items()):
        print(f"{name}\t{len(ids)}\t{','.join(ids)}")
    return 0


def cmd_verify(tag_line: str, recs: list[Record]) -> int:
    tag = parse_tag(tag_line)
    if len(recs) != 1:
        print(f"verify needs exactly one theorem (--name), got {len(recs)}")
        return 2
    r = recs[0]
    diffs = [f"{k}: tag {tag[k]}, recomputed {v}" for k, v in (("id", r.id), ("shape", r.shape), ("vocab", r.vocab)) if tag[k] != v]
    print("\n".join(diffs) if diffs else f"{r.name}: the tag matches the compiled statement")
    return 1 if diffs else 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("explain").add_argument("what")
    for name in ("id", "verify"):
        s = sub.add_parser(name)
        if name == "verify":
            s.add_argument("tag")
        s.add_argument("--module", action="append", required=True)
        s.add_argument("--name", action="append", default=[])
        s.add_argument("--exe")
    s = sub.add_parser("waypoints")
    s.add_argument("--module", action="append", required=True)
    s.add_argument("--exe")
    s = sub.add_parser("deps")
    s.add_argument("--module", action="append", required=True)
    s.add_argument(
        "--ids-stdin",
        action="store_true",
        help="read a table `name<TAB>id` of the theorems outside these modules from stdin (`isnad.py id` output)",
    )
    s.add_argument("--exe")
    s = sub.add_parser("tag")
    s.add_argument("--module", action="append", required=True)
    s.add_argument("--name", action="append", default=[])
    s.add_argument(
        "--origin", choices=FROM, help="default: by where the module lives (Tengoku.Seed -> seed, Tengoku.Native -> novel, else translated)"
    )
    s.add_argument("--src", help="default: 0 for seed and novel, - for translated")
    s.add_argument("--write", action="store_true")
    s.add_argument("--exe")
    s.add_argument("--batch", type=int, default=BATCH, help=f"modules per tengoku-isnad process (default {BATCH}; below 1: all in one)")
    s.add_argument("--jobs", type=int, default=JOBS, help=f"batches run at a time (default {JOBS}; 1: one after the other)")
    s = sub.add_parser("check-tags")
    s.add_argument("--module", action="append", required=True)
    s.add_argument("--exe")
    s.add_argument("--batch", type=int, default=BATCH, help=f"modules per tengoku-isnad process (default {BATCH}; below 1: all in one)")
    s.add_argument("--jobs", type=int, default=JOBS, help=f"batches run at a time (default {JOBS}; 1: one after the other)")
    s = sub.add_parser("strip")
    s.add_argument("paths", nargs="+")
    s.add_argument("--write", action="store_true")
    sub.add_parser("tagtest").add_argument("--exe")
    sub.add_parser("selftest").add_argument("--exe")
    sub.add_parser("laws").add_argument("--emit", action="store_true")
    return ap


def main(argv: list[str]) -> int:
    a = build_parser().parse_args(argv)
    if a.cmd == "explain":
        print(explain_tag(a.what) if a.what.lstrip().startswith(TAG_PREFIX) else explain_id(a.what))
        return 0
    if a.cmd == "waypoints":
        return cmd_waypoints(a)
    if a.cmd == "deps":
        return cmd_deps(a)
    if a.cmd == "tag":
        return cmd_tag(a)
    if a.cmd == "strip":
        return cmd_strip(a)
    if a.cmd == "check-tags":
        return cmd_check_tags(a)
    if a.cmd == "tagtest":
        return tagtest(a.exe)
    if a.cmd == "selftest":
        return selftest(a.exe)
    if a.cmd == "laws":
        if a.emit:
            print(laws_script())
            return 0
        return run_laws()
    recs = run_exe(
        [x for m in a.module for x in ("--module", lean_name(m))] + [x for n in a.name for x in ("--name", lean_name(n))],
        a.exe,
    )
    return cmd_id(recs) if a.cmd == "id" else cmd_verify(a.tag, recs)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

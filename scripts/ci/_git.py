"""Shared helpers for the CI gates: diff parsing and tiering. Standard library only."""

from __future__ import annotations

import fnmatch
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(os.environ.get("TENGOKU_CI_ROOT") or Path(__file__).resolve().parents[2])

# Path classes (docs: security plan §3). First match wins.
TIERS = [
    ("derived", ["Tengoku/*/**", "Tengoku/All.lean", "data/stats.json", "data/cache-latest.json"]),
    ("content", ["data/tentative/*.jsonl", "data/staging/*.jsonl", "data/tentative/*/*.jsonl", "data/staging/*/*.jsonl"]),
    ("tombstone", ["data/trusted/*.jsonl"]),
    (
        "tooling",
        [
            "Tengoku.lean",
            "Tengoku/*.lean",
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "scripts/**",
            "TengokuExtract.lean",
            "TengokuAxioms.lean",
            ".github/**",
            "schemas/**",
            ".pre-commit-config.yaml",
            "pyproject.toml",
            ".gitleaks.toml",
        ],
    ),
    ("docs", ["README.md", "CONTRIBUTING.md", "docs/**", "LICENSE*", "*.md"]),
]
APPEND_ONLY = [
    "data/tentative/*.jsonl",
    "data/staging/*.jsonl",
    "data/trusted/*.jsonl",
    "data/tentative/*/*.jsonl",
    "data/staging/*/*.jsonl",
]


# Library keys that cannot exist: Tengoku/Seed/ is the seeded upstream code and Tengoku/Native/ is kept for a later folder. A library
# there would be generated over that folder, and its prefix would make the folder "derived" here. scripts/seed.py keeps the same list
# for the generator; a test holds the two together.
RESERVED_KEYS = ("seed", "native")


def module_name(stem: str) -> str:
    """The module a file is, as Lean writes it: `Tengoku/Lib/A-B` is `Tengoku.Lib.«A-B»` and `Tengoku/Tao/1102.4662` is `Tengoku.Tao.«1102.4662»` (a component that is not a plain
    identifier goes in guillemets; the factory spells manifests, umbrellas and imports the same way, scripts/bump/bundle_layers.py). `stem` is the path without `.lean`."""
    return ".".join(c if re.fullmatch(r"[^\W\d][\w']*", c) else f"«{c}»" for c in stem.split("/"))


def module_stem(mod: str) -> str:
    """The inverse of module_name: the path of a module's file, without `.lean`. A dot inside guillemets is part of the component."""
    return "/".join(m.group(0).strip("«»") for m in re.finditer(r"«[^»]*»|[^.]+", mod))


def _pascal(s: str) -> str:
    return "".join(w[:1].upper() + w[1:] for w in re.split(r"[-_ ]+", s) if w)


def check_key(lib: str) -> str:
    """`lib` as a library key, unless its folder (`Tengoku/<Pascal>/`, compared without case: some file systems have none) is a reserved one."""
    if _pascal(lib).lower() in RESERVED_KEYS:
        fail(
            f"library key {lib!r}: Tengoku/{_pascal(lib)}/ is reserved, not a library's folder ({', '.join(RESERVED_KEYS)} cannot be keys)"
        )
    return lib


def derived_prefixes() -> list[str]:
    """Generated library modules: Tengoku/<Library>/** and Tengoku/<Library>.lean for every data library."""
    libs = {f.stem for tier in ("trusted", "staging", "tentative") for f in (ROOT / "data" / tier).glob("*.jsonl")}
    out = []
    for lib in libs:
        ns = _pascal(check_key(lib))
        out += [f"Tengoku/{ns}/", f"Tengoku/{ns}.lean"]
    return out


def run(*args: str, check: bool = True) -> str:
    # errors="replace": a file with bytes that are not UTF-8 (the fuzzer's corpus has some) must not end a gate in a traceback
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace", check=check).stdout


def run_bytes(*args: str) -> bytes:
    """`run` for output that is not text (git archive)."""
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=True).stdout


def match(path: str, patterns: list[str]) -> bool:
    for p in patterns:
        if fnmatch.fnmatch(path, p):
            return True
        if p.endswith("/**") and path.startswith(p[:-3] + "/"):
            return True
        if "/**" in p and not p.endswith("/**"):
            head, tail = p.split("/**", 1)
            if path.startswith(head + "/") and fnmatch.fnmatch(path, "*" + tail):
                return True
    return False


def tier_of(path: str) -> str:
    # Generated library modules live under Tengoku/<Library>/ — anything not a seeded topic directory.
    if path in ("Tengoku/All.lean", "data/stats.json", "data/cache-latest.json") or any(
        path == d or path.startswith(d) for d in derived_prefixes()
    ):
        return "derived"
    for name, pats in TIERS[1:]:
        if match(path, pats):
            return name
    return "tooling"


def _range(base: str, head: str) -> list[str]:
    if head == "--staged":
        return ["--cached"]
    return [base if "..." in base else f"{base}...{head}"]


def changed_files(base: str, head: str) -> list[tuple[str, str]]:
    """[(status, path)] with status A/M/D/R…; renames reported as D old + A new. head='--staged' means the index."""
    out = []
    for line in run("diff", "--name-status", "-M", *_range(base, head)).splitlines():
        parts = line.split("\t")
        st = parts[0][0]
        if st == "R":
            out.append(("D", parts[1]))
            out.append(("A", parts[2]))
        else:
            out.append((st, parts[-1]))
    return out


_DIFFS: dict[tuple[str, str], dict[str, str]] = {}


def _section_path(section: list[str]) -> str | None:
    """The path a `diff --git` section is about, or None when git quoted it."""
    for line in section:
        for prefix in ("+++ b/", "--- a/"):
            if line.startswith(prefix):
                p = line[len(prefix) :].rstrip("\n").removesuffix("\t")
                return None if p.startswith('"') else p
    head = section[0][len("diff --git ") :].rstrip("\n")  # binary or mode-only: "a/P b/P"
    n = (len(head) - 5) // 2
    return head[2 : 2 + n] if head == f"a/{head[2 : 2 + n]} b/{head[2 : 2 + n]}" else None


def file_diff(base: str, head: str, path: str) -> str:
    """What `git diff -U0 <range> -- <path>` prints. The range is diffed once per run and split by file:
    one git call per file took minutes on a PR touching every seeded module (credits and sorry-advisory
    ran out of their 5-minute budget). Rename detection is off, as a one-path diff has no partner for it
    either; a path git had to quote is looked up with its own call."""
    key = (base, head)
    if key not in _DIFFS:
        whole = run("-c", "core.quotePath=false", "diff", "-U0", "--no-renames", *_range(base, head))
        sections: list[list[str]] = []
        for line in whole.splitlines(keepends=True):
            if line.startswith("diff --git "):
                sections.append([line])
            elif sections:
                sections[-1].append(line)
        _DIFFS[key] = {p: "".join(s) for s in sections if (p := _section_path(s)) is not None}
    found = _DIFFS[key].get(path)
    return found if found is not None else run("diff", "-U0", *_range(base, head), "--", path)


def _parse_added(diff: str) -> list[tuple[int, str]]:
    out, new_no, in_hunk = [], 0, False
    for line in diff.splitlines():
        if line.startswith("@@"):
            m = re.search(r"\+(\d+)(?:,(\d+))?", line)
            new_no, in_hunk = int(m.group(1)), True
        # the `+++ b/path` header comes before the first hunk; inside a hunk a line is content, whatever it starts with (`++ x`)
        elif in_hunk and line.startswith("+"):
            out.append((new_no, line[1:]))
            new_no += 1
        elif in_hunk and line.startswith("-"):
            continue  # a removed line: the new file's line number does not advance
        elif not line.startswith(("diff", "index", "\\")):
            new_no += 1
    return out


def _parse_removed(diff: str) -> list[tuple[int, str]]:
    out, old_no, in_hunk = [], 0, False
    for line in diff.splitlines():
        if line.startswith("@@"):
            m = re.search(r"-(\d+)(?:,(\d+))?", line)
            old_no, in_hunk = int(m.group(1)), True
        # the `--- a/path` header comes before the first hunk; inside a hunk `-- Authors: x` (a removed Lean comment) is content, shown as `--- Authors: x`
        elif in_hunk and line.startswith("-"):
            out.append((old_no, line[1:]))
            old_no += 1
        elif in_hunk and line.startswith("+"):
            continue  # an added line: the old file's line number does not advance
        elif not line.startswith(("diff", "index", "\\")):
            old_no += 1
    return out


def file_diff_single(base: str, head: str, path: str) -> str:
    """Single-path `git diff -U0 --no-renames <range> -- <path>`, bypassing the whole-repo diff cache.

    Use this on huge PRs (e.g. 49k-file evolution bumps) when only a handful of paths need line diffs, so a
    blobless partial clone does not fetch tens of thousands of unrelated blobs.
    """
    return run("-c", "core.quotePath=false", "diff", "-U0", "--no-renames", *_range(base, head), "--", path)


def added_lines(base: str, head: str, path: str) -> list[tuple[int, str]]:
    """(new line number, text) for lines added in the diff of one file."""
    return _parse_added(file_diff(base, head, path))


def added_lines_for(base: str, head: str, path: str) -> list[tuple[int, str]]:
    """Like `added_lines`, but diffs only `path` (never materializes a whole-repo diff)."""
    return _parse_added(file_diff_single(base, head, path))


def removed_lines(base: str, head: str, path: str) -> list[tuple[int, str]]:
    return _parse_removed(file_diff(base, head, path))


def removed_lines_for(base: str, head: str, path: str) -> list[tuple[int, str]]:
    """Like `removed_lines`, but diffs only `path` (never materializes a whole-repo diff)."""
    return _parse_removed(file_diff_single(base, head, path))


PREFETCH_THRESHOLD = 100
PREFETCH_CHUNK = 2000
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
REV_RE = re.compile(r"^[0-9A-Za-z][0-9A-Za-z._/~^@-]*$")


def resolve_tree_sha(rev: str, *, _run=subprocess.run) -> str | None:
    """Resolve `rev` to a canonical 40-hex tree OID via stdin so caller-supplied revs never enter subprocess argv."""
    if not REV_RE.fullmatch(rev):
        return None
    res = _run(
        ["git", "cat-file", "--batch-check=%(objecttype) %(objectname)"],
        cwd=ROOT,
        input=f"{rev}^{{tree}}\n",
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        return None
    parts = res.stdout.strip().split()
    if len(parts) != 2 or parts[0] != "tree" or not SHA_RE.fullmatch(parts[1]):
        return None
    return f"{int(parts[1], 16):040x}"


def prefetch_blobs(
    rev: str,
    paths: list[str],
    *,
    roots: tuple[str, ...] = (),
    label: str = "_git",
    _run=subprocess.run,
) -> None:
    """In a blobless partial clone (`--filter=blob:none`), batch-fetch needed blob OIDs in chunks before
    `git cat-file --batch` so reading 10k-50k files takes seconds instead of sequential HTTPS round-trips."""
    if len(paths) <= PREFETCH_THRESHOLD or rev == "--staged":
        return
    prom = _run(
        ["git", "config", "--get", "remote.origin.promisor"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if prom.returncode != 0 or prom.stdout.strip().lower() != "true":
        return
    tree_sha = resolve_tree_sha(rev, _run=_run)
    if tree_sha is None:
        return
    want = set(paths)
    ls_cmd = ["git", "ls-tree", "-r", "-z", "--end-of-options", tree_sha]
    if roots:
        ls_cmd.extend(["--", *roots])
    ls_res = _run(
        ls_cmd,
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if ls_res.returncode != 0:
        return
    oids: list[str] = []
    seen: set[str] = set()
    for entry in ls_res.stdout.split("\0"):
        if "\t" not in entry:
            continue
        meta, path = entry.split("\t", 1)
        if path not in want:
            continue
        parts = meta.split()
        if len(parts) == 3 and parts[1] == "blob" and SHA_RE.fullmatch(parts[2]) and parts[2] not in seen:
            seen.add(parts[2])
            oids.append(parts[2])
    for idx, i in enumerate(range(0, len(oids), PREFETCH_CHUNK), 1):
        chunk = oids[i : i + PREFETCH_CHUNK]
        try:
            res = _run(
                [
                    "git",
                    "-c",
                    "fetch.negotiationAlgorithm=noop",
                    "fetch",
                    "-q",
                    "--no-tags",
                    "--no-write-fetch-head",
                    "--recurse-submodules=no",
                    "--filter=blob:none",
                    "--stdin",
                    "origin",
                ],
                cwd=ROOT,
                input="\n".join(chunk) + "\n",
                text=True,
                capture_output=True,
                timeout=180,
                check=False,
            )
            if res.returncode != 0:
                print(
                    f"::warning::{label} prefetch chunk {idx} ({len(chunk)} blobs) exited {res.returncode}: {res.stderr.strip()[:200]}",
                    file=sys.stderr,
                )
        except (subprocess.TimeoutExpired, OSError) as exc:
            print(f"::warning::{label} prefetch chunk {idx} ({len(chunk)} blobs) failed: {exc}", file=sys.stderr)
            continue


def read_blobs_bytes(
    rev: str,
    paths: list[str],
    *,
    roots: tuple[str, ...] = (),
    label: str = "_git",
    prefetch: bool = True,
    _run=subprocess.run,
) -> dict[str, bytes]:
    """Read raw bytes of `paths` at `rev` in one `git cat-file --batch` (prefetched in chunks on partial clones)."""
    unique = list(dict.fromkeys(paths))
    if not unique:
        return {}
    if prefetch:
        prefetch_blobs(rev, unique, roots=roots, label=label, _run=_run)
    out: dict[str, bytes] = {}
    prefix = "" if rev == "--staged" else rev
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        assert proc.stdin and proc.stdout
        for p in unique:
            proc.stdin.write(f"{prefix}:{p}\n".encode())
            proc.stdin.flush()
            head = proc.stdout.readline().split()
            if len(head) != 3:  # `<rev>:<path> missing`
                continue
            data = proc.stdout.read(int(head[2]))
            proc.stdout.read(1)  # trailing newline after blob content
            out[p] = data
        proc.stdin.close()
        proc.stdout.close()
        proc.wait()
    return out


def blob(rev: str, path: str) -> bytes | None:
    spec = f":{path}" if rev == "--staged" else f"{rev}:{path}"
    r = subprocess.run(["git", "show", spec], cwd=ROOT, capture_output=True)
    return r.stdout if r.returncode == 0 else None


def deregistered(base: str, path: str) -> bool:
    """A tentative or staging file none of whose records (as of `base`) comes from a source still on the
    allowlist (schemas/sources.json `allowed`, as checked out): its source was taken off the allowlist,
    and the file may be deleted, credits and all (append_only.py, credits.py)."""
    if not path.startswith(("data/tentative/", "data/staging/")):
        return False
    allowed = load_schema("sources.json")["allowed"]
    urls = []
    for line in (blob(base, path) or b"").splitlines():
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
            return False
        if "tombstone" not in r:
            urls.append(str(r.get("source_url", "")))
    return bool(urls) and not any(u.startswith(s) for u in urls for s in allowed)


def gh_output(key: str, value: str) -> None:
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"{key}={value}\n")


def annotation(msg: str) -> str:
    """A workflow-command message: `%`, CR and LF encoded, so text from a PR (a record name) can never end the line and
    start another command."""
    return msg.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def plain(text: str) -> str:
    """Text for the log that can carry no workflow command: a command is `::name::…`, so every `::` is broken up, a
    run of colons too (`:::` → `: : :`; a plain replace left `: ::`, found by scripts/ci/fuzz), and CR dropped. The
    line breaks of a readable message stay."""
    return re.sub(r":(?=:)", ": ", text.replace("\r", ""))


def fail(msg: str) -> None:
    if os.environ.get("GITHUB_ACTIONS"):
        # `::error::` becomes a check-run annotation (what the verdict comment quotes); newlines must be
        # %0A-encoded or GitHub keeps only the first line. The readable form goes to the log too.
        print("::error::" + annotation(msg))
    print("FAIL: " + plain(msg))  # the workflow prints this line; a record name in msg comes from the PR
    sys.exit(1)


def load_schema(name: str) -> dict:
    return json.loads((ROOT / "schemas" / name).read_text())


def library_of(path: str) -> str:
    """data/<tier>/<library>.jsonl → library; data/<tier>/<library>/<file>.jsonl → library."""
    parts = path.split("/")
    return check_key(parts[2] if len(parts) == 4 else Path(path).stem)


def pascal(s: str) -> str:
    """equational-theories -> EquationalTheories (the generated library directory)."""
    check_key(s)
    return "".join(w[:1].upper() + w[1:] for w in s.replace("_", "-").split("-") if w)


def library_of_module(path: str, libraries) -> str | None:
    """Tengoku/<Pascal>/... or Tengoku/<Pascal>.lean -> the library it is generated from (one of `libraries`), else None."""
    parts = path.split("/")
    if len(parts) < 2 or parts[0] != "Tengoku":
        return None
    head = parts[1][:-5] if len(parts) == 2 and parts[1].endswith(".lean") else parts[1]
    return next((lib for lib in libraries if pascal(lib) == head), None)


_DECL = r"(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom)"
_SCOPE_OR_DECL = re.compile(
    r"^[ \t]*(?:(namespace)\s+(\S+)|((?:(?:noncomputable|private|public|protected)\s+)*section\b|mutual\b)[^\n]*|(end)\b[^\n]*|"
    r"(?:(?:@\[[^\]]*\]|private|protected|noncomputable|nonrec|partial|unsafe)\s+)*" + _DECL + r"\s+([^\s(\[{:⦃]+))",
    re.M,
)


def declared_names(text: str) -> set[str]:
    """Full names a Lean module declares: comments and strings ignored (lean_lex), each name resolved against the
    `namespace` blocks around it (`namespace Other … theorem foo` declares `Other.foo`; `_root_.x` declares `x`)."""
    from lean_lex import code_only

    names: set[str] = set()
    stack: list[list[str]] = []  # one entry per block `end` closes: namespaces add their name; sections, mutual add nothing
    for m in _SCOPE_OR_DECL.finditer(code_only(text)):
        ns, ns_name, sec, end, decl = m.groups()
        if ns:
            stack.append(ns_name.split("."))
        elif sec:
            stack.append([])
        elif end:
            if stack:
                stack.pop()
        elif decl:
            prefix = [p for scope in stack for p in scope]
            names.add(decl[len("_root_.") :] if decl.startswith("_root_.") else ".".join(prefix + [decl]))
    return names


def garbled(record: dict) -> bool:
    """A record whose text holds U+FFFD is not the text that was verified (a character split across two stream
    chunks when it was banked): the generator leaves it out (scripts/generate.py), so no module declares it."""
    return any("\ufffd" in str(record.get(f, "")) for f in ("statement", "proof", "context"))


def clash_suffix(library: str) -> str:
    """The suffix scripts/generate.py puts on a record it renames because another library declares the same name
    (generate.clash_suffix: the same rule, and a test holds the two together)."""
    return "__" + re.sub(r"[^A-Za-z0-9]", "_", library)


def unplaced(names: set[str], texts: list[str], suffix: str = "") -> list[str]:
    """Records no candidate module declares. A module may wrap its records in a library namespace
    (`EquationalTheories`), so a declared name counts when it is the record's name or ends with `.<name>`.
    `suffix`: the library's clash suffix. The generator renames a record that another library declares (the last
    component of the outermost clashing name, `Problem6.foo` -> `Problem6.foo__archon_firstproof_p6`, and so every
    name below a renamed parent); the record keeps the name it was banked under, so a declared name counts with
    the suffix taken out of it too, at the end of a component only (`foo__fltextra` is not `foo` renamed for `flt`;
    archon-firstproof-p6, 2026-10-21: 16 renamed records, "in no module the queue compiles", the group ejected for
    a rename the generator itself had made)."""
    declared = set().union(*(declared_names(t) for t in texts)) if texts else set()
    if suffix:
        # the generator appends the suffix to a component, so only the end of one is a rename
        boundary = re.compile(re.escape(suffix) + r"(?=\.|$)")
        declared |= {boundary.sub("", d) for d in declared if suffix in d}
    return sorted(n for n in names if not any(d == n or d.endswith("." + n) for d in declared))

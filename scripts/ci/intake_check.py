#!/usr/bin/env python3
"""intake_check.py <base> <head> [--lint strict|proposed|wide] [--tar OUT.tar] — the checks of an INTAKE PR.

An intake PR carries a factory bundle (competemath/emissary-archangel, scripts/bump): the Lean modules of ONE library that was not in the
tree, cut down to what the factory verified (Gate 2: each theorem's statement entails the original's, kernel-checked; no sorry, no
axioms beyond the three), a manifest of those theorems, and the library's import line in Tengoku/All.lean. This runs no Lean. It checks, from the PR's
git objects only:

  shape       one library; only its modules, its root file, its manifest and report, and ONE added line in Tengoku/All.lean; every file is
              new (a library already in the tree is not intaken again); size caps
  manifest    one JSON line per theorem: name, statement, module, library, toolchain (= lean-toolchain), module = a file of the PR, names unique
              and not already a trusted record of the tree or a theorem of an intake bundle in it
  lint        every module passes the content allow-list (scripts/ci/allowlist.py: known-inert commands, attributes, options; no code that
              runs while compiling) after its header; the header may only import the tree (Tengoku.*) and Lean/Std/Init.
              `--lint proposed` additionally allows notation commands (notation, infix, prefix, postfix, notation3), `scoped` or `local` only: a global one changes how every
              other library parses (2026-10-17: a global `prefix:80 "-"` broke `-(3 * x)` on the reals tree-wide);
              `--lint wide` also allows the macro family (macro, macro_rules, syntax, declare_syntax_cat), `macro`/`syntax` `scoped` or `local` only: they run in Lean's pure macro
              monad, which cannot reach IO, and every word that does (unsafe, IO., run_cmd, #eval, elab, initialize, implemented_by, extern, native_decide, ...) stays refused wherever it appears.
              In every mode a word at column 0 starts a command only if it is a command keyword of the tree's Lean (schemas/command-keywords.json): any other word
              continues the command above (termination_by, by, fun, a proof term) and Lean itself refuses it if it does not parse
  verdicts    the report says `"gate2_unjudged": []`: Gate 2 judged every module the bundle ships (the factory's claim, inside the attested archive)
  provenance  with --tar, the bundle archive is rebuilt from the PR's files (the factory's own reproducible tar) for the workflow to
              check against the factory's build attestation: the bytes the factory built are the bytes in this PR

An EXTEND PR (class `extend`) is the next part of a library that arrived in parts (competemath/emissary-archangel scripts/bump/bundle_layers.py: a library of thousands of
modules cannot be built by the queue in one PR, so it is cut into parts that each import only the seed and the parts before). It is recognised by the new file
data/intake/<library>/parts/NNN.json (the part's report) and gets the same checks on the part, and that it continues what is in the tree:

  shape       the library is in the tree already; new modules (A), the library's root file (M) and manifest (M), the part's report (A), nothing else, and Tengoku/All.lean untouched;
              NNN is the next part (the intake PR is part 1); a part has at most MAX_PART_MODULES modules
  root file   gains exactly one `import` line per new module and changes nothing else
  manifest    only gains lines (the tree's manifest is a byte prefix of the PR's); the new lines are checked as an intake manifest is, and their names are not the library's own either
  provenance  the part's archive: its modules, the root file, the new manifest lines and the report, as the factory built them

What is NOT checked here is the Lean itself: the merge queue builds the library (sealed), and checks axioms of every theorem.
"""

from __future__ import annotations

import json
import os
import re
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))  # scripts/ of the checkout this file is in
import isnad_tag as tg  # noqa: E402
from _git import ROOT, blob, changed_files, fail, module_name, module_stem, pascal, read_blobs_bytes, run  # noqa: E402
from allowlist import unscoped_violations, violations  # noqa: E402
from bundle_tar import write_tar  # noqa: E402
from lean_lex import code_only  # noqa: E402

args = sys.argv[1:]
base, head = args[0], args[1]
lint_mode = args[args.index("--lint") + 1] if "--lint" in args else "strict"
tar_out = args[args.index("--tar") + 1] if "--tar" in args else ""
tar_dir = args[args.index("--tar-dir") + 1] if "--tar-dir" in args else ""
MAX_FILES, MAX_BYTES = 20000, 400 * 1024 * 1024
MAX_WAVE_LIBS, MAX_WAVE_MODULES, MAX_WAVE_FILES, MAX_WAVE_BYTES = 300, 15000, 60000, 1600 * 1024 * 1024
EVO_BASE_RE = re.compile(r"evolution(?:/v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)?")
ALL = "Tengoku/All.lean"
NOTATION_OK = re.compile(r"`(?:notation3?|infix[lr]?|prefix|postfix|scoped|local)`")
MACRO_OK = re.compile(r"`(?:macro|macro_rules|syntax|declare_syntax_cat)`")  # `--lint wide`
LINT_MODES = ("strict", "proposed", "wide")
IMPORT_LINE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)\s*$")
MODULE_LINE = re.compile(r"^\s*(?:module|prelude)\s*$")
TREE_IMPORT = re.compile(r"(?:Tengoku|Lean|Std|Init)(?:\.|$)")

MAX_PART_MODULES = (
    400  # the queue builds a part inside its 40-minute check: about 3 seconds a module on a 4-core runner, measured on lean-pool
)
files = changed_files(base, head)
libs = {m.group(1) for _, p in files if (m := re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", p))}
evo_base_ref = (os.environ.get("PR_BASE_REF") or os.environ.get("TENGOKU_BRANCH_REF") or "").strip().removeprefix("refs/heads/")
evo_wave = "--evolution-wave" in args or bool(EVO_BASE_RE.fullmatch(evo_base_ref))


def _safe_tar_dir(raw: str) -> Path:
    """Validate and confine `--tar-dir` to workspace or temp roots before creating archive files."""
    if not raw or raw.startswith("-") or any(c in raw for c in "\0\r\n") or ".." in Path(raw).parts:
        fail(f"invalid --tar-dir path: {raw!r}")
    cand = Path(raw).resolve()
    allowed_roots = [ROOT.resolve(), Path(tempfile.gettempdir()).resolve()]
    if rt := os.environ.get("RUNNER_TEMP", "").strip():
        allowed_roots.append(Path(rt).resolve())
    if not any(cand == ar or cand.is_relative_to(ar) for ar in allowed_roots):
        fail(f"--tar-dir must stay inside workspace or temp root: {raw!r}")
    clean = "".join(chr(ord(c)) for c in str(cand))
    return Path(clean)


def _check_evolution_wave(sorted_libs: list[str]) -> None:
    """Validate a multi-library single-part intake wave targeting protected `evolution` (`main` stays strictly 1 library)."""
    if len(sorted_libs) > MAX_WAVE_LIBS:
        fail(f"evolution intake wave carries {len(sorted_libs)} libraries (cap {MAX_WAVE_LIBS})")
    if lint_mode not in LINT_MODES:
        fail(f"--lint is one of {', '.join(LINT_MODES)}, not {lint_mode!r}")
    if tar_out:
        fail("--tar cannot represent a multi-library evolution wave; pass --tar-dir")
    wave_errors: list[str] = []
    if any(re.fullmatch(r"data/intake/[^/]+/parts/\d{3}\.json", p) for _, p in files):
        wave_errors.append("a multi-library evolution wave may only carry complete single-part libraries (no parts/NNN.json)")
    if len(files) > MAX_WAVE_FILES:
        wave_errors.append(f"{len(files)} files (cap {MAX_WAVE_FILES}): split the evolution wave")

    ns_to_lib: dict[str, str] = {}
    for wlib in sorted_libs:
        wns = pascal(wlib)
        if wns in ns_to_lib:
            wave_errors.append(f"libraries {ns_to_lib[wns]} and {wlib} collide on namespace Tengoku/{wns}")
        ns_to_lib[wns] = wlib

    lib_files: dict[str, list[str]] = {wlib: [] for wlib in sorted_libs}
    lib_modules: dict[str, set[str]] = {wlib: set() for wlib in sorted_libs}
    for st, p in files:
        if p == ALL:
            if st not in ("A", "M"):
                wave_errors.append(f"{ALL}: unexpected status {st}")
            continue
        matched_lib = ""
        if (m_in := re.fullmatch(r"data/intake/([^/]+)/(manifest\.jsonl|report\.json)", p)) and m_in.group(1) in lib_files:
            matched_lib = m_in.group(1)
        elif (m_um := re.fullmatch(r"Tengoku/([^/]+)\.lean", p)) and m_um.group(1) in ns_to_lib:
            matched_lib = ns_to_lib[m_um.group(1)]
        elif (m_mod := re.fullmatch(r"Tengoku/([^/]+)/.+\.lean", p)) and m_mod.group(1) in ns_to_lib:
            matched_lib = ns_to_lib[m_mod.group(1)]
            lib_modules[matched_lib].add(p)
        if not matched_lib:
            wave_errors.append(f"{p}: not part of any library bundle in {sorted_libs[:5]}")
            continue
        if st != "A":
            wave_errors.append(f"{p}: an intake wave only adds files (status {st}); a library already in the tree is not intaken again")
        lib_files[matched_lib].append(p)

    check_base_paths: list[str] = []
    for wlib in sorted_libs:
        wns = pascal(wlib)
        check_base_paths.extend([f"Tengoku/{wns}.lean", f"Tengoku/{wns}", f"data/intake/{wlib}"])
    in_base = set(run("ls-tree", "--name-only", base, "--", *check_base_paths).splitlines()) - {""}
    for wlib in sorted_libs:
        wns = pascal(wlib)
        if any(x in in_base for x in (f"Tengoku/{wns}.lean", f"Tengoku/{wns}", f"data/intake/{wlib}")):
            wave_errors.append(f"{wlib} is already in the tree (Tengoku/{wns} exists at base): a library is intaken once")

    all_diff = [
        ln for ln in run("diff", "-U0", f"{base}...{head}", "--", ALL).splitlines() if ln[:1] in "+-" and ln[:3] not in ("+++", "---")
    ]
    norm_added = sorted(re.sub(r"^\+public\s+", "+", ln) for ln in all_diff if ln.startswith("+"))
    want_added = sorted(f"+import Tengoku.{pascal(wlib)}" for wlib in sorted_libs)
    if any(ln.startswith("-") for ln in all_diff) or norm_added != want_added:
        wave_errors.append(f"{ALL} must gain exactly one `import Tengoku.<Ns>` per library and remove nothing (diff: {all_diff[:6]})")

    read_paths = [p for _, p in files if p != ALL]
    head_blobs = read_blobs_bytes(head, read_paths, roots=("Tengoku", "data/intake"), label="intake_check")

    def show_wave(path: str) -> str:
        raw = head_blobs.get(path)
        if raw is None:
            raw = blob(head, path) or b""
        return raw.decode("utf-8")

    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    existing: set[str] = set()
    wave_lib_set = set(sorted_libs)
    for tier in ("trusted", "intake"):
        for f in (ROOT / "data" / tier).glob("**/*.jsonl"):
            if f.stem not in wave_lib_set and f.parent.name not in wave_lib_set:
                for m in re.finditer(r'"name":\s*"([^"]+)"', f.read_text(errors="replace")):
                    existing.add(m.group(1))

    wave_qualified_seen: dict[str, str] = {}
    total_theorems = 0
    for wlib in sorted_libs:
        wns = pascal(wlib)
        wmanifest_path = f"data/intake/{wlib}/manifest.jsonl"
        wreport_path = f"data/intake/{wlib}/report.json"
        wumbrella = f"Tengoku/{wns}.lean"
        for req in (wmanifest_path, wreport_path, wumbrella):
            if req not in head_blobs and blob(head, req) is None:
                wave_errors.append(f"{wlib}: missing required file {req}")
        try:
            rep_doc = json.loads(show_wave(wreport_path))
        except Exception as e:  # noqa: BLE001
            rep_doc = {}
            wave_errors.append(f"{wreport_path} is not a JSON report: {e}")
        unjudged_w = rep_doc.get("gate2_unjudged") if isinstance(rep_doc, dict) else None
        if unjudged_w != []:
            wave_errors.append(
                f"{wreport_path}: gate2_unjudged is {str(unjudged_w)[:120]}, it must be []: "
                "the bundle must come from a factory run that proves Gate 2 judged every module it ships"
            )
        try:
            rows = [json.loads(ln) for ln in show_wave(wmanifest_path).splitlines() if ln.strip()]
        except Exception as e:  # noqa: BLE001
            rows = []
            wave_errors.append(f"{wmanifest_path} is not JSON lines: {e}")
        if not rows:
            wave_errors.append(f"{wmanifest_path}: the manifest has no theorem: a bundle that carries none is empty")
        seen_lib: set[str] = set()
        mods_lib = lib_modules[wlib]
        for i, r in enumerate(rows, 1):
            where = f"{wlib} manifest line {i}"
            if not isinstance(r, dict):
                wave_errors.append(f"{where}: not a JSON object")
                continue
            for k in ("name", "statement", "module", "library", "toolchain"):
                if not isinstance(r.get(k), str) or not r[k].strip():
                    wave_errors.append(f"{where}: `{k}` missing")
            if r.get("library") != wlib:
                wave_errors.append(f"{where}: library {r.get('library')!r}, expected {wlib!r}")
            if r.get("toolchain") != toolchain:
                wave_errors.append(f"{where}: toolchain {r.get('toolchain')!r}, the tree is on {toolchain!r}")
            mod = r.get("module")
            if not isinstance(mod, str) or f"{module_stem(mod)}.lean" not in mods_lib:
                wave_errors.append(f"{where}: module {mod} is not a file of {wlib} in this PR")
            name = r.get("name") if isinstance(r.get("name"), str) else ""
            if name in seen_lib:
                wave_errors.append(f"{where}: {name} twice")
            seen_lib.add(name)
            if "." in name:
                if name in existing:
                    wave_errors.append(f"{where}: {name} is already a trusted record or a bundle theorem of the tree")
                elif name in wave_qualified_seen and wave_qualified_seen[name] != wlib:
                    wave_errors.append(f"{where}: {name} also declared by {wave_qualified_seen[name]} in this wave")
                else:
                    wave_qualified_seen[name] = wlib
        total_theorems += len(rows)

    allowed_options = set(json.loads((ROOT / "schemas" / "allowed-options.json").read_text())["allowed"])
    command_keywords = set(json.loads((ROOT / "schemas" / "command-keywords.json").read_text())["commands"])
    total_bytes = 0
    for p in sorted(p for _, p in files if p.endswith(".lean") and p != ALL):
        raw_p = head_blobs.get(p)
        if raw_p is None:
            raw_p = blob(head, p)
        if raw_p is None:
            wave_errors.append(f"{p}: not readable at {head}")
            continue
        try:
            text = raw_p.decode("utf-8")
        except UnicodeDecodeError:
            wave_errors.append(f"{p}: not valid UTF-8")
            continue
        total_bytes += len(text)
        body = []
        code = code_only(text).split("\n")
        for k, ln in enumerate(text.split("\n")):
            m = IMPORT_LINE.match(code[k])
            if m and not TREE_IMPORT.match(m.group(1)):
                wave_errors.append(f"{p}: imports {m.group(1)}, which is not the tree")
            body.append("" if m or MODULE_LINE.match(ln) else ln)
        vs = violations("\n".join(body), allowed_options, command_keywords)
        if lint_mode in ("proposed", "wide"):
            vs = [v for v in vs if not NOTATION_OK.search(v)]
        if lint_mode == "wide":
            vs = [v for v in vs if not MACRO_OK.search(v)]
        if lint_mode in ("proposed", "wide"):
            vs += unscoped_violations("\n".join(body), macro=lint_mode == "wide")
        for v in vs[:3]:
            wave_errors.append(f"{p}: {v}")
    total_mods = sum(len(v) for v in lib_modules.values())
    if total_mods > MAX_WAVE_MODULES:
        wave_errors.append(f"{total_mods} modules in wave (cap {MAX_WAVE_MODULES}): split into smaller waves")
    if total_bytes > MAX_WAVE_BYTES:
        wave_errors.append(f"{total_bytes} bytes of Lean (cap {MAX_WAVE_BYTES})")
    if wave_errors:
        fail(
            f"intake wave PR ({len(sorted_libs)} libraries): "
            + "; ".join(wave_errors[:12])
            + (f"; and {len(wave_errors) - 12} more" if len(wave_errors) > 12 else "")
        )

    if tar_dir:
        out_root = _safe_tar_dir(tar_dir)
        out_root.mkdir(parents=True, exist_ok=True)
        canonical = os.environ.get("TENGOKU_ISNAD_REQUIRED") == "1"
        for idx, wlib in enumerate(sorted_libs):
            members: dict[str, bytes] = {}
            for p in lib_files[wlib]:
                raw_b = head_blobs.get(p)
                if raw_b is None:
                    raw_b = blob(head, p)
                if raw_b is None:
                    fail(f"{p} is not readable at {head}")
                if canonical and p.endswith(".lean"):
                    try:
                        raw_b = tg.canonical_text(raw_b.decode("utf-8")).encode("utf-8")
                    except UnicodeDecodeError:
                        pass
                key = p.split("/", 3)[3] if p.startswith("data/intake/") else p
                members[key] = raw_b
            tpath = out_root / f"{idx:03d}-{wlib}.tar"
            print(f"archive rebuilt: {tpath} sha256 {write_tar(members, str(tpath))}")
    print(f"intake wave ok: {len(sorted_libs)} libraries, {total_mods} modules, {total_theorems} theorems, lint {lint_mode}")


if evo_wave and len(libs) > 1:
    _check_evolution_wave(sorted(libs))
    sys.exit(0)
if len(libs) != 1:
    fail(f"an intake PR has exactly one data/intake/<library>/manifest.jsonl (found {sorted(libs)})")
lib = next(iter(libs))
ns = pascal(lib)
part_files = [p for _, p in files if re.fullmatch(rf"data/intake/{re.escape(lib)}/parts/\d{{3}}\.json", p)]
extending = bool(part_files)
if len(part_files) > 1:
    fail(f"an extend PR adds one part, not {len(part_files)}: {part_files}")
MANIFEST, UMBRELLA = f"data/intake/{lib}/manifest.jsonl", f"Tengoku/{ns}.lean"
LEAN = ".lean"


def is_module(p: str) -> bool:
    """A Lean module of this library's folder."""
    return p.startswith(f"Tengoku/{ns}/") and p.endswith(LEAN)


def member_name(p: str) -> str:
    """The name a file has inside the archive the factory attested: the part's report is report.json, a data/intake file loses its data/intake/<library>/ prefix."""
    if extending and p == part_files[0]:
        return "report.json"
    return p.split("/", 3)[3] if p.startswith("data/intake/") else p


def allowed_paths(p: str) -> bool:
    if extending:
        return p in (MANIFEST, UMBRELLA, part_files[0]) or is_module(p)
    return p in (MANIFEST, f"data/intake/{lib}/report.json", UMBRELLA, ALL) or is_module(p)


errors: list[str] = []
for st, p in files:
    if not allowed_paths(p):
        errors.append(f"{p}: not part of {lib}'s " + ("part" if extending else "bundle"))
    elif extending:
        want = "M" if p in (MANIFEST, UMBRELLA) else "A"
        if st != want:
            errors.append(f"{p}: an extend PR {'modifies' if want == 'M' else 'adds'} this file (status {st})")
    elif p != ALL and st != "A":
        errors.append(f"{p}: an intake PR only adds files (status {st}); a library already in the tree is not intaken again")
in_tree = bool(run("ls-tree", "--name-only", base, UMBRELLA, f"Tengoku/{ns}").strip())
if extending:
    # a part continues a library that is in the tree: its root file and manifest are there, and this is the next part (the intake PR was part 1)
    if not in_tree or blob(base, MANIFEST) is None:
        errors.append(f"{lib} is not in the tree (no Tengoku/{ns}.lean and manifest at base): an extend PR continues a library that is")
    done = [
        int(m.group(1))
        for q in run("ls-tree", "-r", "--name-only", base, f"data/intake/{lib}/parts").split("\n")
        if (m := re.search(r"/(\d{3})\.json$", q))
    ]
    wanted = max(done, default=1) + 1
    got = int(part_files[0][-8:-5])
    if got != wanted:
        errors.append(f"this is part {got:03d}, the next one is {wanted:03d}: parts merge in order")
else:
    # a library already in the tree is not intaken again: its root file or directory must not exist at base (new files under an
    # existing Tengoku/<Ns>/ are all status A, so the status check above does not see them)
    if in_tree:
        errors.append(f"{lib} is already in the tree (Tengoku/{ns} exists at base): a library is intaken once")
if len(files) > MAX_FILES:
    errors.append(f"{len(files)} files (cap {MAX_FILES}): split the bundle")


def show(path: str) -> str:
    """The blob as text; raises on a blob that is not UTF-8 (Lean source must be)."""
    return (blob(head, path) or b"").decode("utf-8")


# Tengoku/All.lean: exactly one new import line, nothing removed (an extend PR leaves it alone: the library is in it already)
all_diff = [ln for ln in run("diff", "-U0", f"{base}...{head}", "--", ALL).splitlines() if ln[:1] in "+-" and ln[:3] not in ("+++", "---")]
if not extending and all_diff != [f"+import Tengoku.{ns}"] and all_diff != [f"+public import Tengoku.{ns}"]:
    errors.append(f"{ALL} must gain exactly `import Tengoku.{ns}` and change nothing else (diff: {all_diff[:4]})")

# manifest
toolchain = (ROOT / "lean-toolchain").read_text().strip()
modules = {p for _, p in files if p.startswith(f"Tengoku/{ns}/")}
seen: set[str] = set()
manifest_new = b""  # an extend PR's new manifest lines, as bytes (the archive holds exactly these)
if extending:
    # the manifest only gains lines: the tree's is a byte prefix of the PR's, and what follows is the part's
    old_bytes, new_bytes = blob(base, MANIFEST) or b"", blob(head, MANIFEST) or b""
    if not new_bytes.startswith(old_bytes) or (old_bytes and not old_bytes.endswith(b"\n")):
        errors.append(
            "manifest.jsonl may only gain lines at its end: the tree's lines are changed or reordered, or the last one has no line break"
        )
        manifest_new = b""
    else:
        manifest_new = new_bytes[len(old_bytes) :]
    seen = {
        m.group(1) for m in re.finditer(r'"name":\s*"([^"]+)"', old_bytes.decode("utf-8", errors="replace"))
    }  # the library's own earlier theorems
try:
    manifest = [json.loads(ln) for ln in (manifest_new.decode("utf-8") if extending else show(MANIFEST)).splitlines() if ln.strip()]
except Exception as e:  # noqa: BLE001
    manifest = []
    errors.append(f"manifest.jsonl is not JSON lines: {e}")
# what is in the tree: the trusted records and the theorems of the intake bundles already merged. Staging and tentative records are not
# built into the tree (the generator renames a clash when one is promoted), so a name they share with this bundle proves nothing
existing: set[str] = set()
tree_files = [
    f
    for tier in ("trusted", "intake")
    for f in (ROOT / "data" / tier).glob("**/*.jsonl")
    if f.stem != lib and f.parent.name != lib  # the library's own records are what this bundle translates
]
for f in tree_files:
    for m in re.finditer(r'"name":\s*"([^"]+)"', f.read_text(errors="replace")):
        existing.add(m.group(1))
if extending:
    # the part's report says which part it is, of which library; the root file gains an import per new module, and nothing else changes
    try:
        rep = json.loads(show(part_files[0]))
        if rep.get("part") != int(part_files[0][-8:-5]) or rep.get("library") != lib:
            errors.append(f"{part_files[0]} says part {rep.get('part')!r} of {rep.get('library')!r}")
    except Exception as e:  # noqa: BLE001
        errors.append(f"{part_files[0]} is not a JSON report: {e}")
    new_mods = sorted(module_name(p[: -len(LEAN)]) for p in (q for _, q in files) if is_module(p))
    if len(new_mods) > MAX_PART_MODULES:
        errors.append(f"{len(new_mods)} modules in one part (cap {MAX_PART_MODULES}): cut the bundle into smaller parts")

    def norm(ln: str) -> str:
        return re.sub(r"^\s*public\s+", "", ln.strip())

    def lines_of(text: str) -> list[str]:
        """The lines of a file; the empty item `split` adds after a final line break is not a line (a file with and a file without one are the same lines)."""
        parts = text.split("\n")
        return parts[:-1] if text.endswith("\n") else parts

    wanted_lines = {f"import {m}" for m in new_mods}
    head_lines = lines_of(show(UMBRELLA))
    if sorted(norm(ln) for ln in head_lines if norm(ln) in wanted_lines) != sorted(wanted_lines):
        errors.append(f"{UMBRELLA} must import each new module exactly once")
    if [ln for ln in head_lines if norm(ln) not in wanted_lines] != lines_of((blob(base, UMBRELLA) or b"").decode("utf-8")):
        errors.append(f"{UMBRELLA} may only gain the imports of the new modules")
# Gate 2 judged every module the bundle ships. The factory says so in the report (`gate2_unjudged`, emissary bundle.py compose: the modules Gate 2 gave no verdict are cut with their
# importers and the field is empty by construction), and the report is inside the archive the provenance step below checks against the factory's attestation (built by main's workflow
# only). A report without the field, or with modules in it, is a bundle from a factory that does not prove it (2026-10-17: navier-stokes-euler part 1 shipped 89 modules that
# two Gate 2 shards ran out of memory and time on; the field did not exist, and nothing in this gate noticed).
REPORT = part_files[0] if extending else f"data/intake/{lib}/report.json"
try:
    report_doc = json.loads(show(REPORT))
except Exception as e:  # noqa: BLE001
    report_doc = {}
    errors.append(f"{REPORT} is not a JSON report: {e}")
unjudged = report_doc.get("gate2_unjudged") if isinstance(report_doc, dict) else None
if unjudged != []:
    errors.append(
        f"{REPORT}: gate2_unjudged is {str(unjudged)[:120]}, it must be []: the bundle must come from a factory run that proves Gate 2 judged every module it ships "
        "(emissary-archangel bundle.py compose cuts the modules without a verdict and records them in gate2_left_out)"
    )
if not manifest:
    errors.append(
        "the manifest has no theorem: " + ("a part that carries none is empty" if extending else "a bundle that carries none is empty")
    )
for i, r in enumerate(manifest, 1):
    where = f"manifest line {i}"
    if not isinstance(r, dict):
        errors.append(f"{where}: not a JSON object")
        continue
    for k in ("name", "statement", "module", "library", "toolchain"):
        if not isinstance(r.get(k), str) or not r[k].strip():
            errors.append(f"{where}: `{k}` missing")
    if r.get("library") != lib:
        errors.append(f"{where}: library {r.get('library')!r}, expected {lib!r}")
    if r.get("toolchain") != toolchain:
        errors.append(f"{where}: toolchain {r.get('toolchain')!r}, the tree is on {toolchain!r}")
    mod = r.get("module")
    if not isinstance(mod, str) or f"{module_stem(mod)}.lean" not in modules:
        errors.append(f"{where}: module {mod} is not a file of this PR")
    name = r.get("name") if isinstance(r.get("name"), str) else ""  # a non-string name was reported above; it is never hashed
    if name in seen:
        errors.append(f"{where}: {name} twice")
    seen.add(name)
    # a record's name is the declaration as written in its file (inside `namespace X`, `theorem foo` is stored as `foo`; `hφ₀` as `h`): a bare
    # bundle name equal to one proves nothing about the real names; only a qualified name is compared (the merge queue's build decides the rest)
    if "." in name and name in existing:
        errors.append(f"{where}: {name} is already a trusted record or a bundle theorem of the tree (a bundle must not declare it again)")

# lint
allowed_options = set(json.loads((ROOT / "schemas" / "allowed-options.json").read_text())["allowed"])
command_keywords = set(json.loads((ROOT / "schemas" / "command-keywords.json").read_text())["commands"])
if lint_mode not in LINT_MODES:
    fail(f"--lint is one of {', '.join(LINT_MODES)}, not {lint_mode!r}")
total = 0
for p in sorted(p for _, p in files if p.endswith(LEAN) and p != ALL):
    try:
        text = show(p)
    except UnicodeDecodeError:
        errors.append(f"{p}: not valid UTF-8")
        continue
    total += len(text)
    body = []
    # comments and strings blanked, newlines kept: a docstring line that reads `import them.` is prose, not an import
    code = code_only(text).split("\n")
    for k, ln in enumerate(text.split("\n")):
        m = IMPORT_LINE.match(code[k])  # a comment after the module name is blank here, so it is part of the line
        if m and not TREE_IMPORT.match(m.group(1)):
            errors.append(f"{p}: imports {m.group(1)}, which is not the tree")
        body.append("" if m or MODULE_LINE.match(ln) else ln)
    vs = violations("\n".join(body), allowed_options, command_keywords)
    if lint_mode in ("proposed", "wide"):
        vs = [v for v in vs if not NOTATION_OK.search(v)]
    if lint_mode == "wide":
        vs = [v for v in vs if not MACRO_OK.search(v)]
    if lint_mode in (
        "proposed",
        "wide",
    ):  # what these modes allow, they allow `scoped` or `local` only: a global notation leaks into every other library (2026-10-17)
        vs += unscoped_violations("\n".join(body), macro=lint_mode == "wide")
    for v in vs[:3]:
        errors.append(f"{p}: {v}")
if total > MAX_BYTES:
    errors.append(f"{total} bytes of Lean (cap {MAX_BYTES})")
if errors:
    fail(
        f"{'extend' if extending else 'intake'} PR for {lib}: "
        + "; ".join(errors[:12])
        + (f"; and {len(errors) - 12} more" if len(errors) > 12 else "")
    )

# the archive the factory attested, rebuilt from this PR's files (scripts/ci/bundle_tar.py: the same function as the factory's)
if tar_out or tar_dir:
    # Raw bytes while the lane's PRs are untagged: the factory archives the modules as it wrote them. In the canonical form once TENGOKU_ISNAD_REQUIRED is 1, when the factory
    # archives that form too (a module with a one-line docstring is not the same bytes in both, and the attestation covers exactly one of them).
    canonical = os.environ.get("TENGOKU_ISNAD_REQUIRED") == "1"
    members = {}
    for _, p in files:
        if p == ALL:
            continue
        raw = blob(head, p)  # the blob's own bytes: text mode would turn CRLF into LF and choke on invalid UTF-8
        if raw is None:
            fail(f"{p} is not readable at {head}")
        if extending and p == MANIFEST:
            raw = manifest_new  # the part's archive holds its own lines only
        if (
            canonical and p.endswith(".lean")
        ):  # the factory attested the modules before their isnad tags existed: in the canonical form, which does not see them (born_tagged.py)
            try:
                raw = tg.canonical_text(raw.decode("utf-8")).encode("utf-8")
            except UnicodeDecodeError:
                pass
        members[member_name(p)] = raw
    if tar_out:
        print(f"archive rebuilt: {tar_out} sha256 {write_tar(members, tar_out)}")
    if tar_dir:
        out_root = _safe_tar_dir(tar_dir)
        out_root.mkdir(parents=True, exist_ok=True)
        tpath = out_root / f"000-{lib}.tar"
        print(f"archive rebuilt: {tpath} sha256 {write_tar(members, str(tpath))}")
if extending:
    print(f"extend ok: {lib}: part {part_files[0][-8:-5]}, {len(modules)} modules, {len(manifest)} theorems, lint {lint_mode}")
else:
    print(f"intake ok: {lib}: {len(modules)} modules, {len(manifest)} theorems, lint {lint_mode}")

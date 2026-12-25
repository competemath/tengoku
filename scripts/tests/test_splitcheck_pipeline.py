from __future__ import annotations

import ast
import hashlib
import http.server
import io
import json
import os
import socketserver
import stat
import sys
import tempfile
import threading
import unittest
import urllib.error
import zipfile
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[2]
SPLITCHECK_DIR = REPO_ROOT / "tools" / "splitcheck"
sys.path.insert(0, str(SPLITCHECK_DIR))

import fetch_artifact as fa  # noqa: E402
import pipeline as pl  # noqa: E402
from hints import patch_nanoda as pn  # noqa: E402
from olean_export import export_modules as em  # noqa: E402
from olean_export import patch_lean4export as ple  # noqa: E402

SYNTHETIC_NANODA = {
    "src/lib.rs": "pub mod env;\n",
    "src/tc.rs": """impl<'p> Tc<'p> {
    fn hint_check(&self) -> Option<(Name, ReducibilityHint)> {
        if true {
            if false {
                return None
            } else if let Some(Declar::Theorem { info, .. }) = self.env.get_declar(&name) {
                return Some((info.name, ReducibilityHint::Opaque))
            }
        }
        None
    }

    fn unfold(&self) -> Option<()> {
        let (name, levels) = self.ctx.try_const_info(fun)?;
        let (def_uparams, def_value) = self.env.get_declar_val(&name)?;
        Some(())
    }

    pub fn check_all_declars_serial(&self) {
        for declar in self.declars.values() {
            self.check_declar(declar);
        }
    }

    pub fn par(&self) {
                                    if let Some((_, declar)) = self.declars.get_index(idx) {
                                        self.check_declar(declar);
                                    } else {}
    }
}
""",
    "src/util.rs": "impl<'p> ExportFile<'p> {\n}\n",
    "src/main.rs": "fn main() {\n    // Check the environment\n    export_file.check_all_declars();\n}\n",
}

SYNTHETIC_LEAN4EXPORT = """import Lean
open Lean
structure Context where
  env : Environment
def M.run (env : Environment) (act : M α) : IO α :=
  ReaderT.run (r := { env }) do act
def initState (env : Environment) (cliOptions : List String := []) : M Unit := do
  for (_, constInfo) in env.constants do
    let _ := (← read).env.find? constInfo.name
"""


class _RangeHandler(http.server.BaseHTTPRequestHandler):
    payload: bytes = b""
    fail_once: bool = False

    def log_message(self, fmt: str, *args) -> None:
        return

    def do_GET(self) -> None:  # noqa: N802
        if self.path.startswith("/api/json"):
            body = json.dumps({"ok": True}).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if self.path.startswith("/api/redirect"):
            self.send_response(302)
            self.send_header("Location", f"http://127.0.0.1:{self.server.server_address[1]}/download.zip")
            self.end_headers()
            return
        if _RangeHandler.fail_once:
            _RangeHandler.fail_once = False
            self.send_response(500)
            self.end_headers()
            return
        rng = self.headers.get("Range", "")
        if not rng.startswith("bytes="):
            self.send_response(400)
            self.end_headers()
            return
        lo_s, hi_s = rng[len("bytes=") :].split("-")
        lo, hi = int(lo_s), min(int(hi_s), len(self.payload) - 1)
        chunk = self.payload[lo : hi + 1]
        self.send_response(206)
        self.send_header("Content-Range", f"bytes {lo}-{hi}/{len(self.payload)}")
        self.send_header("Content-Length", str(len(chunk)))
        self.end_headers()
        self.wfile.write(chunk)


class TestSplitcheckPipeline(unittest.TestCase):
    def test_patch_nanoda_idempotent_and_errors(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "src").mkdir()
            for rel, content in SYNTHETIC_NANODA.items():
                (root / rel).write_text(content, encoding="utf-8")
            msg1 = pn.patch_checkout(td)
            self.assertIn("patched:", msg1)
            self.assertTrue((root / "src" / "hints.rs").is_file())
            self.assertIn("pub mod hints;", (root / "src" / "lib.rs").read_text(encoding="utf-8"))
            msg2 = pn.patch_checkout(td)
            self.assertEqual(msg2, "patch_nanoda: already patched")
            with mock.patch.dict(os.environ, {"NANODA_HINTS_CHECKOUT": td}):
                pn.main([])
            with self.assertRaises(SystemExit):
                pn.patch_checkout(str(root / "missing"))
            with mock.patch.dict(os.environ, {}, clear=False):
                os.environ.pop("NANODA_HINTS_CHECKOUT", None)
                with self.assertRaises(SystemExit):
                    pn.main([])

    def test_patch_lean4export_and_export_modules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            l4e = Path(td) / "l4e"
            l4e.mkdir()
            (l4e / "Export.lean").write_text(SYNTHETIC_LEAN4EXPORT, encoding="utf-8")
            (l4e / "Main.lean").write_text("def main : IO Unit := pure ()\n", encoding="utf-8")
            m1 = ple.patch_checkout(str(l4e))
            self.assertIn("patched:", m1)
            self.assertEqual(ple.patch_checkout(str(l4e)), "olean-export: already patched")
            ple.main([str(l4e)])
            with self.assertRaises(SystemExit):
                ple.patch_checkout(str(l4e / "missing"))

            # Test export_modules with guillemet directory + fake exporter binary
            lib = Path(td) / "lib"
            out = Path(td) / "out"
            (lib / "Arxiv" / "1102.4662").mkdir(parents=True)
            (lib / "Arxiv" / "1102.4662" / "Base.olean").write_bytes(b"b")
            (lib / "Arxiv" / "1102.4662" / "Main.olean").write_bytes(b"m")
            (lib / "Arxiv" / "_frugal" / "slice.olean").parent.mkdir(parents=True)
            (lib / "Arxiv" / "_frugal" / "slice.olean").write_bytes(b"s")

            fake = Path(td) / "fake-exporter"
            fake.write_text(
                """#!/usr/bin/env python3
import json, pathlib, sys
flag, lst = sys.argv[1], sys.argv[2]
rows = [r for r in pathlib.Path(lst).read_text().splitlines() if r]
# Emit >256 KB of stderr warnings before writing stdout to prove shards never deadlock on OS pipe buffers.
sys.stderr.buffer.write(b"W" * (262144) + b"\\n")
sys.stderr.buffer.flush()
if flag == "--imports":
    for r in rows:
        print(json.dumps(["Arxiv.«1102.4662».Base"] if r.endswith("Main.olean") else []))
elif flag == "--batch":
    for r in rows:
        pathlib.Path(r.split("\\t")[0]).write_text('{"meta":{}}\\n')
""",
                encoding="utf-8",
            )
            os.chmod(fake, os.stat(fake).st_mode | stat.S_IXUSR)
            em.main(["--lib", str(lib), "--root", "Arxiv.«1102.4662».Main", "--exporter", str(fake), "--out", str(out), "--jobs", "2"])
            self.assertTrue((out / "modules.list").is_file())
            self.assertTrue((out / "modules.stats.json").is_file())

            # Failing shard with verbose stderr reports tail and cleans up sibling shards
            bad_dir = Path(td) / "badbin"
            bad_dir.mkdir()
            bad_fake = bad_dir / "fake-exporter"
            bad_fake.write_text(
                """#!/usr/bin/env python3
import sys
sys.stderr.buffer.write(b"E" * 131072 + b"\\nfatal exporter shard failure\\n")
sys.stderr.buffer.flush()
sys.exit(2)
""",
                encoding="utf-8",
            )
            os.chmod(bad_fake, os.stat(bad_fake).st_mode | stat.S_IXUSR)
            with self.assertRaises(SystemExit) as cm_bad:
                em.export_library([str(lib)], ["Arxiv.«1102.4662».Main"], str(bad_fake), str(out), jobs=2)
            self.assertIn("fatal exporter shard failure", str(cm_bad.exception))
            with self.assertRaises(SystemExit):
                em.export_library([str(lib)], ["Missing.Root"], str(fake), str(out))
            with self.assertRaises(SystemExit):
                em.export_library([str(lib)], ["Arxiv.«1102.4662».Main"], str(fake), str(out), jobs=0)

    def test_fetch_artifact_range_server_and_zipslip_defense(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            zip_buf = io.BytesIO()
            with zipfile.ZipFile(zip_buf, "w", zipfile.ZIP_DEFLATED) as zf:
                zf.writestr("sub/hello.txt", "verified-payload")
                zf.writestr("sub/", "")
            zip_bytes = zip_buf.getvalue()
            digest = "sha256:" + hashlib.sha256(zip_bytes).hexdigest()

            _RangeHandler.payload = zip_bytes
            _RangeHandler.fail_once = True
            with socketserver.TCPServer(("127.0.0.1", 0), _RangeHandler) as srv:
                port = srv.server_address[1]
                th = threading.Thread(target=srv.serve_forever, daemon=True)
                th.start()
                try:
                    with mock.patch.dict(os.environ, {"GH_TOKEN": "test-tok"}):
                        self.assertEqual(fa.api("/api/json", follow=True, base_url=f"http://127.0.0.1:{port}/"), {"ok": True})
                        self.assertEqual(
                            fa.api("/api/redirect", follow=False, base_url=f"http://127.0.0.1:{port}/"),
                            f"http://127.0.0.1:{port}/download.zip",
                        )
                        with self.assertRaises(ValueError):
                            fa.api("x", base_url="file:///etc/passwd")

                    def fake_api(path: str, follow: bool = True):
                        if follow:
                            return {
                                "artifacts": [
                                    {
                                        "id": 77,
                                        "name": "shadow-tables",
                                        "expired": False,
                                        "created_at": "2026-12-24T00:00:00Z",
                                        "size_in_bytes": len(zip_bytes),
                                        "digest": digest,
                                    }
                                ]
                            }
                        return f"http://127.0.0.1:{port}/download.zip?sig=ok"

                    out_dir = root / "unpacked"
                    with mock.patch("time.sleep", return_value=None):
                        count = fa.fetch_run_artifact("competemath/tengoku", "12345", "shadow-tables", str(out_dir), api_fn=fake_api)
                    self.assertEqual(count, 1)
                    self.assertEqual((out_dir / "sub" / "hello.txt").read_text(encoding="utf-8"), "verified-payload")
                finally:
                    srv.shutdown()

            # ZipSlip path traversal and symlink entries must be refused!
            bad_zip = root / "bad.zip"
            with zipfile.ZipFile(bad_zip, "w") as zf:
                zf.writestr("../../escape.txt", "nope")
            with self.assertRaises(ValueError):
                fa.safe_extract_zip(str(bad_zip), str(root / "dest"))

            sym_zip = root / "sym.zip"
            with zipfile.ZipFile(sym_zip, "w") as zf:
                zi = zipfile.ZipInfo("link")
                zi.external_attr = (stat.S_IFLNK | 0o777) << 16
                zf.writestr(zi, "/etc/passwd")
            with self.assertRaises(ValueError):
                fa.safe_extract_zip(str(sym_zip), str(root / "dest2"))

            # Test patiently fatal HTTP 404 exit
            def fail_404():
                raise urllib.error.HTTPError("https://api.github.com/x", 404, "Not Found", {}, None)  # type: ignore[arg-type]

            with self.assertRaises(SystemExit):
                fa.patiently("missing", fail_404, deadline=9999999999.0)

            attempts = {"n": 0}

            def flaky():
                attempts["n"] += 1
                if attempts["n"] == 1:
                    raise OSError("transient")
                return "recovered"

            with mock.patch("time.sleep", return_value=None):
                self.assertEqual(fa.patiently("flaky", flaky, deadline=9999999999.0), "recovered")
            with mock.patch.dict(os.environ, {}, clear=False):
                os.environ.pop("GITHUB_REPOSITORY", None)
                with self.assertRaises(SystemExit):
                    fa.main(["--run", "1", "--name", "a", "--out", str(root / "o")])

    def test_pipeline_plan_chunks_split_hints_bisect_gather_and_join(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tables = root / "tables"
            tables.mkdir()
            work = root / "w"

            # Fake splitter, bookkeeper, nanoda, and nanoda_hints scripts exercising all branches of pipeline.py
            fake_splitter = root / "fake-splitter"
            fake_splitter.write_text(
                """#!/usr/bin/env python3
import json, pathlib, sys
cmd = sys.argv[1]
if cmd == "plan":
    print(json.dumps({
        "decl_lines": 6,
        "exprs": 120,
        "target_nodes": 50,
        "chunks": [
            {"chunk": 0, "lo": 0, "hi": 2, "own_nodes": 40},
            {"chunk": 1, "lo": 2, "hi": 6, "own_nodes": 80},
        ],
    }))
elif cmd == "emit":
    lo = int(sys.argv[sys.argv.index("--lo") + 1])
    hi = int(sys.argv[sys.argv.index("--hi") + 1])
    out = sys.argv[sys.argv.index("--out") + 1]
    depth = int(sys.argv[sys.argv.index("--inline-depth") + 1])
    whole = "--whole" in sys.argv
    pathlib.Path(out).write_text(json.dumps({"lo": lo, "hi": hi, "depth": depth, "whole": whole}) + "\\n")
    print(json.dumps({"own_decl_lines": hi - lo, "copied_decl_lines": 1, "stub_decl_lines": 1, "bytes": 128}))
elif cmd == "show":
    d = int(sys.argv[sys.argv.index("--decl") + 1])
    print(json.dumps({"decl": d, "kind": "thm", "names": [f"T.{d}"], "theorems_used_directly": ["T.0"], "other_constants_used_directly": []}))
""",
                encoding="utf-8",
            )
            fake_bookkeeper = root / "fake-bookkeeper"
            fake_bookkeeper.write_text(
                """#!/usr/bin/env python3
import json, pathlib, sys
cmd = sys.argv[1]
if cmd == "receipt":
    nd = json.loads(pathlib.Path(sys.argv[2]).read_text().splitlines()[0])
    out = sys.argv[sys.argv.index("--out") + 1]
    has_kernel = "--nanoda" in sys.argv
    # Force chunk [2, 6) to split unless cut to <= 2 decls, and require hint on [0, 2) unless whole=True
    lo, hi, whole = nd["lo"], nd["hi"], nd["whole"]
    if has_kernel and lo == 0 and hi == 2 and not whole:
        rec = {"format": "splitcheck-receipt/1", "kernel": {"ok": False, "exit": 101}}
        pathlib.Path(out + ".json").write_text(json.dumps(rec))
        print(json.dumps(rec))
        sys.exit(1)
    if has_kernel and hi - lo > 2:
        sys.stderr.write("memory limit hit\\n")
        rec = {"format": "splitcheck-receipt/1", "kernel": {"ok": False, "exit": 137}}
        pathlib.Path(out + ".json").write_text(json.dumps(rec))
        print(json.dumps(rec))
        sys.exit(1)
    rec = {"format": "splitcheck-receipt/1", "kernel": {"ok": True, "exit": 0, "seconds": 0.1, "peak_rss_bytes": 1024} if has_kernel else None}
    pathlib.Path(out + ".json").write_text(json.dumps(rec))
    pathlib.Path(out + ".bin").write_bytes(b"bin")
    pathlib.Path(out + ".uses.bin").write_bytes(b"uses")
    print(json.dumps(rec))
elif cmd == "join":
    rep_p = sys.argv[sys.argv.index("--report") + 1]
    out_p = sys.argv[sys.argv.index("--out") + 1]
    rep = {
        "verdict": "accepted",
        "reason": None,
        "chunks": 3,
        "names": 6,
        "table_digest": "sha256:00",
        "classes": {"thm": 4, "def": 2},
        "axioms": ["propext"],
        "assumed_statements_matched": 2,
        "refused_targets": [],
        "chunks_without_uses": [],
        "all_theorems": {"checked_theorems": 4, "refused_count": 0, "refused_sample": [], "unknown_count": 0},
    }
    pathlib.Path(out_p).write_bytes(b"tbl")
    pathlib.Path(rep_p).write_text(json.dumps(rep))
    print(json.dumps(rep))
""",
                encoding="utf-8",
            )
            fake_hints = root / "fake-hints"
            fake_hints.write_text(
                """#!/usr/bin/env python3
print("HINT\\tExtra.Lemma")
print("WHO\\tT.1\\tExtra.Lemma")
print("REFUSED\\t1")
""",
                encoding="utf-8",
            )
            fake_nanoda = root / "fake-nanoda"
            fake_nanoda.write_text("#!/usr/bin/env python3\n", encoding="utf-8")
            for p in (fake_splitter, fake_bookkeeper, fake_hints, fake_nanoda):
                os.chmod(p, os.stat(p).st_mode | stat.S_IXUSR)

            env = {
                "SPLITCHECK_KNOWN_HINTS": "0",
            }
            with mock.patch.dict(os.environ, env):
                pl.main(
                    [
                        "plan",
                        "--splitter",
                        str(fake_splitter),
                        "--tables",
                        str(tables),
                        "--work",
                        str(work),
                        "--target-nodes",
                        "50",
                        "--one-per-module-from",
                        "1",
                    ]
                )
                self.assertTrue((work / "plan.json").is_file())

                with self.assertRaises(SystemExit) as cm_chunks:
                    pl.main(
                        [
                            "chunks",
                            "--splitter",
                            str(fake_splitter),
                            "--bookkeeper",
                            str(fake_bookkeeper),
                            "--nanoda",
                            str(fake_nanoda),
                            "--hints-bin",
                            str(fake_hints),
                            "--tables",
                            str(tables),
                            "--work",
                            str(work),
                            "--threads",
                            "2",
                            "--mem-cap-gb",
                            "1",
                        ]
                    )
                self.assertEqual(cm_chunks.exception.code, 0)
                self.assertEqual(pl.pieces(str(work / "receipts"), "c00001"), ["c00001a", "c00001b"])

                # Test gather into a fresh destination directory
                gathered = root / "gathered"
                pl.gather([str(root)], str(gathered))
                self.assertEqual(pl.pieces(str(gathered / "receipts"), "c00000"), ["c00000"])
                self.assertEqual(pl.pieces(str(gathered / "receipts"), "c00001"), ["c00001a", "c00001b"])

                with self.assertRaises(SystemExit) as cm_join:
                    pl.main(
                        [
                            "join",
                            "--bookkeeper",
                            str(fake_bookkeeper),
                            "--work",
                            str(gathered),
                            "--all-theorems",
                            "--require-target-axioms",
                            "--targets",
                            "T.1",
                            "--refuse-for-targets",
                            "sorryAx",
                        ]
                    )
                self.assertEqual(cm_join.exception.code, 0)

                # Test bisect helper + resource step helpers
                pl.main(
                    [
                        "bisect",
                        "--splitter",
                        str(fake_splitter),
                        "--bookkeeper",
                        str(fake_bookkeeper),
                        "--nanoda",
                        str(fake_nanoda),
                        "--tables",
                        str(tables),
                        "--work",
                        str(work),
                        "--chunk",
                        "0",
                        "--threads",
                        "1",
                    ]
                )
                self.assertTrue((work / "bisect-0.json").is_file())
                self.assertEqual(pl._next_resource_step("stack", 4, 256), (4, 1024))
                self.assertEqual(pl._next_resource_step("stack", 4, 1024), (1, 8192))
                self.assertEqual(pl._next_resource_step("memory", 4, 256), (1, 256))
                self.assertIsNone(pl._next_resource_step("memory", 1, 8192))
                self.assertEqual(
                    pl._select_chunks([{"chunk": 0}, {"chunk": 1}, {"chunk": 2}, {"chunk": 3}], "1/2", "1,last"),
                    [{"chunk": 1}, {"chunk": 3}],
                )

                # When --max-decls skips a chunk larger than max_decls and --max-splits=0 prevents splitting,
                # chunks must record tries=[] and exit 1 cleanly without raising IndexError on row["tries"][-1].
                work_skip = root / "w_skip"
                work_skip.mkdir()
                (work_skip / "plan.json").write_text(
                    json.dumps(
                        {
                            "decl_lines": 4,
                            "exprs": 40,
                            "target_nodes": 50,
                            "chunks": [{"chunk": 0, "lo": 0, "hi": 4, "own_nodes": 40}],
                        }
                    ),
                    encoding="utf-8",
                )
                with self.assertRaises(SystemExit) as cm_skip:
                    pl.main(
                        [
                            "chunks",
                            "--splitter",
                            str(fake_splitter),
                            "--bookkeeper",
                            str(fake_bookkeeper),
                            "--nanoda",
                            str(fake_nanoda),
                            "--tables",
                            str(tables),
                            "--work",
                            str(work_skip),
                            "--max-decls",
                            "1",
                            "--max-splits",
                            "0",
                        ]
                    )
                self.assertEqual(cm_skip.exception.code, 1)
                skip_rows = [
                    json.loads(line) for line in (work_skip / "chunks-all.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()
                ]
                self.assertEqual(len(skip_rows), 1)
                self.assertFalse(skip_rows[0]["ok"])
                self.assertEqual(skip_rows[0]["tries"], [])

    def test_splitcheck_python39_ast_compatibility(self) -> None:
        for py_path in sorted(SPLITCHECK_DIR.rglob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, getattr(ast, "Match", ()), f"{py_path} uses Python 3.10+ match statement")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "zip":
                    self.assertFalse(
                        any(kw.arg == "strict" for kw in node.keywords),
                        f"{py_path}:{node.lineno} uses Python 3.10+ zip(strict=...)",
                    )


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Turn a checkout of nanoda into `nanoda_hints`: an UNTRUSTED aid that reports which proofs a check reached for.

Nothing `nanoda_hints` prints is trusted: `splitter` uses the named theorems to carry their proofs along, and the
resulting chunk is checked again by unmodified `nanoda_bin` + `bookkeeper`.
"""

from __future__ import annotations

import os
import sys

HINTS_RS = """//! UNTRUSTED AID (see tools/splitcheck/hints/patch_nanoda.py). Never part of a verdict.
use std::cell::RefCell;
use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::sync::{Once, OnceLock};
use std::time::{Duration, Instant};

static MODE: OnceLock<String> = OnceLock::new();
static START: OnceLock<Instant> = OnceLock::new();
static REFUSED: AtomicUsize = AtomicUsize::new(0);
static TIMER: Once = Once::new();

thread_local! {
    static MINE: RefCell<HashSet<usize>> = RefCell::new(HashSet::new());
}

fn mode() -> &'static str { MODE.get_or_init(|| std::env::var("NANODA_HINTS").unwrap_or_default()) }

pub fn on() -> bool { matches!(mode(), "1" | "soon" | "time") }

pub fn timed() -> bool { mode() == "time" }

static TIMES: [(&str, AtomicU64, AtomicUsize); 3] =
    [("theorem", AtomicU64::new(0), AtomicUsize::new(0)), ("definition", AtomicU64::new(0), AtomicUsize::new(0)), ("other", AtomicU64::new(0), AtomicUsize::new(0))];

pub fn took(kind: usize, t: Duration) -> &'static str {
    TIMES[kind].1.fetch_add(t.as_micros() as u64, Relaxed);
    TIMES[kind].2.fetch_add(1, Relaxed);
    TIMES[kind].0
}

pub fn start() { START.get_or_init(Instant::now); }

pub fn want(name_idx: usize) {
    if on() {
        MINE.with(|m| m.borrow_mut().insert(name_idx));
    }
}

pub fn begin() { MINE.with(|m| m.borrow_mut().clear()) }

pub fn refuse() -> Vec<usize> {
    REFUSED.fetch_add(1, Relaxed);
    if mode() == "soon" {
        TIMER.call_once(|| {
            let so_far = START.get_or_init(Instant::now).elapsed().max(Duration::from_secs(10));
            std::thread::spawn(move || {
                std::thread::sleep(so_far);
                finish();
            });
        });
    }
    let mut v: Vec<usize> = MINE.with(|m| m.borrow().iter().copied().collect());
    v.sort();
    v
}

pub fn finish() {
    if timed() {
        for (kind, micros, n) in &TIMES {
            println!("TOTAL\\t{}\\t{:.1}\\t{}", kind, micros.load(Relaxed) as f64 / 1e6, n.load(Relaxed));
        }
    }
    let n = REFUSED.load(Relaxed);
    println!("REFUSED\\t{}", n);
    std::process::exit(if n > 0 { 101 } else { 0 });
}
"""

EDITS: dict[str, list[tuple[str, str]]] = {
    "src/lib.rs": [
        ("pub mod env;\n", "pub mod env;\npub mod hints;\n"),
    ],
    "src/tc.rs": [
        (
            """            } else if let Some(Declar::Theorem { info, .. }) = self.env.get_declar(&name) {
                return Some((info.name, ReducibilityHint::Opaque))
            }
        }
        None
    }
""",
            """            } else if let Some(Declar::Theorem { info, .. }) = self.env.get_declar(&name) {
                return Some((info.name, ReducibilityHint::Opaque))
            } else if let Some(Declar::Axiom { .. }) = self.env.get_declar(&name) {
                if matches!(name.dag_marker(), crate::util::DagMarker::ExportFile) {
                    crate::hints::want(name.idx());
                }
            }
        }
        None
    }
""",
        ),
        (
            """        let (name, levels) = self.ctx.try_const_info(fun)?;
        let (def_uparams, def_value) = self.env.get_declar_val(&name)?;
""",
            """        let (name, levels) = self.ctx.try_const_info(fun)?;
        if let Some(Declar::Axiom { .. }) = self.env.get_declar(&name) {
            if matches!(name.dag_marker(), crate::util::DagMarker::ExportFile) {
                crate::hints::want(name.idx());
            }
        }
        let (def_uparams, def_value) = self.env.get_declar_val(&name)?;
""",
        ),
        (
            """    pub fn check_all_declars_serial(&self) {
        for declar in self.declars.values() {
            self.check_declar(declar);
        }
    }
""",
            """    pub fn check_all_declars_serial(&self) {
        for declar in self.declars.values() {
            self.check_declar_or_note(declar);
        }
    }

    fn check_declar_or_note(&self, declar: &Declar<'p>) {
        if crate::hints::on() {
            crate::hints::begin();
            let from = std::time::Instant::now();
            if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.check_declar(declar))).is_err() {
                let names: Vec<String> = crate::hints::refuse().iter().map(|i| self.name_string_at(*i)).collect();
                let mut said: String = names.iter().map(|n| format!("HINT\\t{}\\n", n)).collect();
                said.push_str(&format!("WHO\\t{}\\t{}", self.name_string_at(declar.info().name.idx()), names.join(" ")));
                println!("{}", said);
            }
            if crate::hints::timed() {
                let t = from.elapsed();
                let kind = match declar {
                    Declar::Theorem { .. } => 0,
                    Declar::Definition { .. } | Declar::Opaque { .. } => 1,
                    _ => 2,
                };
                let kind = crate::hints::took(kind, t);
                if t.as_secs() >= 2 {
                    println!("TIME\\t{:.1}\\t{}\\t{}", t.as_secs_f64(), kind, self.name_string_at(declar.info().name.idx()));
                }
            }
        } else {
            self.check_declar(declar)
        }
    }
""",
        ),
        (
            """                                    if let Some((_, declar)) = self.declars.get_index(idx) {
                                        self.check_declar(declar);
                                    } else {""",
            """                                    if let Some((_, declar)) = self.declars.get_index(idx) {
                                        self.check_declar_or_note(declar);
                                    } else {""",
        ),
    ],
    "src/util.rs": [
        (
            "impl<'p> ExportFile<'p> {\n",
            """impl<'p> ExportFile<'p> {
    pub fn name_string_at(&self, idx: usize) -> String {
        match self.dag.names.get_index(idx).copied() {
            None | Some(crate::name::Name::Anon) => String::new(),
            Some(crate::name::Name::Str(pfx, sfx, _)) => {
                let mut s = self.name_string_at(pfx.idx());
                if !s.is_empty() {
                    s.push('.');
                }
                s + self.dag.strings.get_index(sfx.idx()).map(|x| x.as_ref()).unwrap_or("")
            }
            Some(crate::name::Name::Num(pfx, n, _)) => {
                let mut s = self.name_string_at(pfx.idx());
                if !s.is_empty() {
                    s.push('.');
                }
                s + &n.to_string()
            }
        }
    }

""",
        ),
    ],
    "src/main.rs": [
        (
            """    // Check the environment
    export_file.check_all_declars();
""",
            """    // Check the environment
    if nanoda_lib::hints::on() {
        nanoda_lib::hints::start();
        std::panic::set_hook(Box::new(|_| {}));
    }
    export_file.check_all_declars();
    if nanoda_lib::hints::on() {
        nanoda_lib::hints::finish();
    }
""",
        ),
    ],
}


def _checked_checkout_dir(root_dir: str) -> str:
    import tempfile

    real = os.path.realpath(root_dir)
    cwd_real = os.path.realpath(os.getcwd())
    roots = [
        os.path.realpath(r)
        for r in (
            cwd_real,
            os.path.dirname(cwd_real),
            os.path.dirname(os.path.dirname(cwd_real)),
            tempfile.gettempdir(),
            os.environ.get("RUNNER_TEMP", ""),
        )
        if r
    ]
    if not any(real == r or real.startswith(r + os.sep) for r in roots):
        sys.exit(f"patch_nanoda: checkout must reside inside workspace or temp directory: {real}")
    return real


def patch_checkout(root_dir: str) -> str:
    root = _checked_checkout_dir(root_dir)
    if not os.path.isdir(root):
        sys.exit(f"patch_nanoda: directory not found: {root}")
    hints_path = os.path.realpath(os.path.join(root, "src", "hints.rs"))
    if not hints_path.startswith(root + os.sep):
        sys.exit("patch_nanoda: invalid src/hints.rs path")
    if os.path.exists(hints_path):
        msg = "patch_nanoda: already patched"
        print(msg)
        return msg
    for rel, edits in EDITS.items():
        full = os.path.realpath(os.path.join(root, rel))
        if not full.startswith(root + os.sep) or not os.path.isfile(full):
            sys.exit(f"patch_nanoda: invalid target file: {rel}")
        with open(full, encoding="utf-8") as f:
            src = f.read()
        for old, new in edits:
            if src.count(old) != 1:
                sys.exit(f"patch_nanoda: {rel}: expected 1 occurrence of {old[:60]!r}, found {src.count(old)}")
            src = src.replace(old, new, 1)
        with open(full, "w", encoding="utf-8") as f:
            f.write(src)
    with open(hints_path, "w", encoding="utf-8") as f:
        f.write(HINTS_RS)
    msg = f"patched: {sum(len(e) for e in EDITS.values())} edits, new src/hints.rs"
    print(msg)
    return msg


def main(argv: list[str] | None = None) -> None:
    args = sys.argv[1:] if argv is None else argv
    target = os.environ.get("NANODA_HINTS_CHECKOUT") or (args[0] if args else "")
    if not target:
        sys.exit("usage: patch_nanoda.py <nanoda-checkout> (or set NANODA_HINTS_CHECKOUT)")
    patch_checkout(target)


if __name__ == "__main__":
    main()

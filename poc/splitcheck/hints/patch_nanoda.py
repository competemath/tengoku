#!/usr/bin/env python3
"""Turn a checkout of nanoda into `nanoda_hints`: an UNTRUSTED aid that says which proofs a check reached for.

A chunk gives the kernel other chunks' theorems as bare statements (axioms). Now and then a check needs one of
those theorems' proofs: the kernel wants to unfold it, finds an axiom, and refuses. This build of nanoda, run
with NANODA_HINTS=1, does two things differently:

  * whenever it would unfold a constant and finds an axiom, it remembers the axiom's name, and keeps it if the
    declaration it was checking is then refused;
  * it does not stop at the first declaration it refuses, so one pass finds every such name in the chunk.

With NANODA_HINTS=soon it ends early: having first refused a declaration at second t, it goes on to second 2t and
stops. Many chunks are refused for one early definition that a whole library uses (12-08: Riemann, 43 of 54 chunks);
what else there is to find turns up in the next round, and all the rounds together cost a few times the last refusal's
second, never many times the whole chunk's.

With NANODA_HINTS=time it also says where the time goes: `TIME<tab>seconds<tab>kind<tab>name` for every declaration
that takes two seconds or more, and at the end `TOTAL<tab>kind<tab>seconds<tab>count` (summed over all threads).

It prints, as it refuses each declaration, one `HINT<tab>name` line per remembered axiom and one
`WHO<tab>declaration<tab>names` line; at the end `REFUSED<tab>count`.

Nothing it says is trusted. The splitter uses the names to carry those proofs along, and the chunk is then
checked again by the unmodified kernel; a wrong or missing hint can only make that check refuse.

    patch_nanoda.py <nanoda checkout at the pinned commit>      then: cargo build --release

Each edit must apply exactly once, as in emissary's patch-lean4export.py.
"""
import sys

HINTS_RS = '''//! UNTRUSTED AID (see poc/splitcheck/hints/patch_nanoda.py). Never part of a verdict.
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
    /// what the declaration this thread is checking has wanted so far (indices into the file's name table)
    static MINE: RefCell<HashSet<usize>> = RefCell::new(HashSet::new());
}

fn mode() -> &'static str { MODE.get_or_init(|| std::env::var("NANODA_HINTS").unwrap_or_default()) }

/// Is this run a hints pass?
pub fn on() -> bool { matches!(mode(), "1" | "soon" | "time") }

/// Is it one that takes times?
pub fn timed() -> bool { mode() == "time" }

static TIMES: [(&str, AtomicU64, AtomicUsize); 3] =
    [("theorem", AtomicU64::new(0), AtomicUsize::new(0)), ("definition", AtomicU64::new(0), AtomicUsize::new(0)), ("other", AtomicU64::new(0), AtomicUsize::new(0))];

/// A declaration of this kind (0 theorem, 1 definition or opaque, 2 anything else) took this long.
pub fn took(kind: usize, t: Duration) -> &'static str {
    TIMES[kind].1.fetch_add(t.as_micros() as u64, Relaxed);
    TIMES[kind].2.fetch_add(1, Relaxed);
    TIMES[kind].0
}

/// The run starts.
pub fn start() { START.get_or_init(Instant::now); }

/// The kernel wanted the value of the constant with this name index and found an axiom.
pub fn want(name_idx: usize) {
    if on() {
        MINE.with(|m| m.borrow_mut().insert(name_idx));
    }
}

/// A declaration's check starts.
pub fn begin() { MINE.with(|m| m.borrow_mut().clear()) }

/// The declaration was refused: what it had wanted. In a `soon` run, the first refusal sets the end of the run.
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

/// The end of a hints pass.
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
'''

EDITS = {
    "src/lib.rs": [
        ("pub mod env;\n", "pub mod env;\npub mod hints;\n"),
    ],
    "src/tc.rs": [
        # an axiom at the head of something the kernel tries to unfold: remember it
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
        # the general path: unfolding the head of any term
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
        # a refused declaration does not end a hints pass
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
    /// The dotted name at an index of the export file's name table (hints pass only).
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
        std::panic::set_hook(Box::new(|_| {})); // refusals are counted, not printed
    }
    export_file.check_all_declars();
    if nanoda_lib::hints::on() {
        nanoda_lib::hints::finish();
    }
""",
        ),
    ],
}


def main():
    root = sys.argv[1]
    for path, edits in EDITS.items():
        src = open(f"{root}/{path}").read()
        for old, new in edits:
            if src.count(old) != 1:
                sys.exit(f"patch: {path}: expected exactly one occurrence of {old[:70]!r}, found {src.count(old)}")
            src = src.replace(old, new)
        open(f"{root}/{path}", "w").write(src)
    open(f"{root}/src/hints.rs", "w").write(HINTS_RS)
    print(f"patched: {sum(len(e) for e in EDITS.values())} edits, new src/hints.rs")


if __name__ == "__main__":
    main()

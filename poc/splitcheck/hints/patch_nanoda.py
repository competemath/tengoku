#!/usr/bin/env python3
"""Turn a checkout of nanoda into `nanoda_hints`: an UNTRUSTED aid that says which proofs a check reached for.

A chunk gives the kernel other chunks' theorems as bare statements (axioms). Now and then a check needs one of
those theorems' proofs: the kernel wants to unfold it, finds an axiom, and refuses. This build of nanoda, run
with NANODA_HINTS=1, does two things differently:

  * whenever it would unfold a constant and finds an axiom, it remembers the axiom's name, and keeps it if the
    declaration it was checking is then refused;
  * it does not stop at the first declaration it refuses, so one pass finds every such name in the chunk.

With NANODA_HINTS=defs it does the same but skips the theorems, which is where a chunk's time goes: 12-08, in all 43
Riemann chunks that were refused at first, one declaration was refused; in the four looked at it was one and the same
definition (`Rat.instEncodable`), carried along without its proofs.

At the end it prints one `HINT<tab>name` line per kept axiom, one `WHO<tab>declaration<tab>names` line per refused
declaration, and `REFUSED<tab>count`.

Nothing it says is trusted. The splitter uses the names to carry those proofs along, and the chunk is then
checked again by the unmodified kernel; a wrong or missing hint can only make that check refuse.

    patch_nanoda.py <nanoda checkout at the pinned commit>      then: cargo build --release

Each edit must apply exactly once, as in emissary's patch-lean4export.py.
"""
import sys

HINTS_RS = '''//! UNTRUSTED AID (see poc/splitcheck/hints/patch_nanoda.py). Never part of a verdict.
use std::cell::RefCell;
use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

static MODE: OnceLock<String> = OnceLock::new();
/// each refused declaration, with the axioms it wanted the value of (indices into the file's name table)
static REFUSED: Mutex<Vec<(usize, Vec<usize>)>> = Mutex::new(Vec::new());

thread_local! {
    /// what the declaration this thread is checking has wanted so far
    static MINE: RefCell<HashSet<usize>> = RefCell::new(HashSet::new());
}

fn mode() -> &'static str { MODE.get_or_init(|| std::env::var("NANODA_HINTS").unwrap_or_default()) }

/// Is this run a hints pass?
pub fn on() -> bool { matches!(mode(), "1" | "defs") }

/// Does it skip theorems?
pub fn defs_only() -> bool { mode() == "defs" }

/// The kernel wanted the value of the constant with this name index and found an axiom.
pub fn want(name_idx: usize) {
    if on() {
        MINE.with(|m| m.borrow_mut().insert(name_idx));
    }
}

/// A declaration's check starts.
pub fn begin() { MINE.with(|m| m.borrow_mut().clear()) }

/// The declaration with this name index was refused.
pub fn refuse(name_idx: usize) {
    let mut v: Vec<usize> = MINE.with(|m| m.borrow().iter().copied().collect());
    v.sort();
    REFUSED.lock().unwrap().push((name_idx, v));
}

pub fn refused() -> Vec<(usize, Vec<usize>)> { REFUSED.lock().unwrap().clone() }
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
            if crate::hints::defs_only() && matches!(declar, Declar::Theorem { .. }) {
                return;
            }
            crate::hints::begin();
            if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.check_declar(declar))).is_err() {
                crate::hints::refuse(declar.info().name.idx());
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
        std::panic::set_hook(Box::new(|_| {})); // refusals are counted, not printed
    }
    export_file.check_all_declars();
    if nanoda_lib::hints::on() {
        let refused = nanoda_lib::hints::refused();
        let mut all: Vec<usize> = refused.iter().flat_map(|(_, v)| v.iter().copied()).collect();
        all.sort();
        all.dedup();
        for idx in all {
            println!("HINT\\t{}", export_file.name_string_at(idx));
        }
        for (who, v) in &refused {
            let names: Vec<String> = v.iter().map(|i| export_file.name_string_at(*i)).collect();
            println!("WHO\\t{}\\t{}", export_file.name_string_at(*who), names.join(" "));
        }
        println!("REFUSED\\t{}", refused.len());
        std::process::exit(if refused.is_empty() { 0 } else { 101 });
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

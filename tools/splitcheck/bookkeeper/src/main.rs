//! bookkeeper — TRUSTED. Small on purpose: read it before trusting a result.
//!
//! A big proof export is checked in pieces ("chunks"), each by a stock kernel. A chunk holds some
//! declarations in full and *assumes* the statements of theorems proved in other chunks (written as
//! axioms). The kernel vouches for one chunk at a time. This program vouches for the sum:
//!
//!   receipt  Streams one chunk to a kernel and, from the very same bytes, computes a fingerprint of
//!            every declaration in it. The fingerprint is a hash of the declaration's content
//!            (names, universe levels and expression trees), so it does not depend on how a chunk
//!            happens to number things, nor on the names of bound variables (no kernel reads those).
//!   join     Reads the receipts in order and keeps one table: name -> (kind, fingerprint).
//!            A chunk is admitted only if its kernel accepted it and
//!              * every axiom in it is either a permitted axiom, or the statement of a theorem that an
//!                EARLIER chunk proved, fingerprint for fingerprint;
//!              * every other declaration either is new or is identical to what the table already
//!                has under that name.
//!            Nothing is ever taken on the splitter's word: a wrong split can only be refused.
//!            It also follows, from each target, what each declaration uses (receipts list it per chunk)
//!            down to the permitted axioms the target rests on, and refuses a target resting on `sorryAx`
//!            (or whose axiom reachability is unknown when `--refuse-for-targets` or `--require-target-axioms` is active).
//!   compare  Checks that a "solution" table proves the statements of a "challenge" table: every
//!            definition the challenge's statements rest on is identical in both, and each target is
//!            a proven theorem with the same statement. With --solution-closed-over-challenge it also
//!            accounts for every solution constant, so the challenge table need not be complete.
//!
//! Why this is enough: in each chunk the kernel saw definitions and types in full, and theorems
//! either in full or as axioms. Replacing an axiom by a theorem with the same statement, proved
//! earlier from the same definitions, keeps everything the kernel accepted well typed. "Earlier"
//! rules out circular reasoning between chunks.

use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Instant;

type Fp = [u8; 32];

const C_AXIOM: u8 = 1;
const C_DEF: u8 = 2;
const C_THM: u8 = 3;
const C_OPAQUE: u8 = 4;
const C_QUOT: u8 = 5;
const C_IND: u8 = 6;
const C_CTOR: u8 = 7;
const C_REC: u8 = 8;
const CLASS_NAMES: [&str; 9] = ["", "axiom", "def", "thm", "opaque", "quot", "inductive", "ctor", "rec"];
const ENTRY: usize = 65; // name hash, class, fingerprint
const ROW: usize = 69; // entry + home chunk

fn die(msg: String) -> ! {
    eprintln!("bookkeeper: {}", msg);
    std::process::exit(2);
}

// ---------------------------------------------------------------- hashing
// Every hash input is a tag byte followed by fixed-size fields; anything of variable length carries
// its length first. So two different contents never produce the same input.

struct Hs(blake3::Hasher);
impl Hs {
    fn new(tag: u8) -> Hs {
        let mut h = blake3::Hasher::new();
        h.update(&[tag]);
        Hs(h)
    }
    fn fp(mut self, f: &Fp) -> Hs {
        self.0.update(f);
        self
    }
    fn u(mut self, v: u64) -> Hs {
        self.0.update(&v.to_le_bytes());
        self
    }
    fn s(mut self, s: &str) -> Hs {
        self.0.update(&(s.len() as u64).to_le_bytes());
        self.0.update(s.as_bytes());
        self
    }
    fn fps(mut self, fs: &[Fp]) -> Hs {
        self.0.update(&(fs.len() as u64).to_le_bytes());
        for f in fs {
            self.0.update(f);
        }
        self
    }
    fn fin(self) -> Fp {
        *self.0.finalize().as_bytes()
    }
}

fn hex(f: &[u8]) -> String {
    f.iter().map(|b| format!("{:02x}", b)).collect()
}

fn name_step_str(pre: &Fp, s: &str) -> Fp {
    Hs::new(0x02).fp(pre).s(s).fin()
}
fn name_step_num(pre: &Fp, i: u64) -> Fp {
    Hs::new(0x03).fp(pre).u(i).fin()
}
fn anon() -> Fp {
    Hs::new(0x01).fin()
}
/// The hash of a dotted name as a person would write it (`Nat.add_comm`).
fn name_hash_of(dotted: &str) -> Fp {
    let mut h = anon();
    for c in dotted.split('.') {
        h = match c.parse::<u64>() {
            Ok(i) if !c.is_empty() && c.bytes().all(|b| b.is_ascii_digit()) => name_step_num(&h, i),
            _ => name_step_str(&h, c),
        };
    }
    h
}

// ---------------------------------------------------------------- line shapes (strict)

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NameStr {
    pre: u32,
    str: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NameNum {
    pre: u32,
    i: u64,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ConstE {
    name: u32,
    us: Vec<u32>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AppE {
    #[serde(rename = "fn")]
    f: u32,
    arg: u32,
}
#[derive(Deserialize, Clone, Copy)]
enum Bi {
    #[serde(rename = "default")]
    Default,
    #[serde(rename = "implicit")]
    Implicit,
    #[serde(rename = "strictImplicit")]
    StrictImplicit,
    #[serde(rename = "instImplicit")]
    InstImplicit,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BinderE {
    name: u32,
    #[serde(rename = "type")]
    ty: u32,
    body: u32,
    #[serde(rename = "binderInfo")]
    bi: Bi,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LetE {
    name: u32,
    #[serde(rename = "type")]
    ty: u32,
    value: u32,
    body: u32,
    nondep: bool,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProjE {
    #[serde(rename = "typeName")]
    type_name: u32,
    idx: u64,
    #[serde(rename = "struct")]
    st: u32,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MDataE {
    expr: u32,
    data: Value,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AxiomD {
    name: u32,
    #[serde(rename = "levelParams")]
    lps: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DefD {
    name: u32,
    #[serde(rename = "levelParams")]
    lps: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    value: u32,
    hints: Value,
    safety: String,
    all: Vec<u32>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ThmD {
    name: u32,
    #[serde(rename = "levelParams")]
    lps: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    value: u32,
    all: Vec<u32>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OpaqueD {
    name: u32,
    #[serde(rename = "levelParams")]
    lps: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    value: u32,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
    all: Vec<u32>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct QuotD {
    name: u32,
    #[serde(rename = "levelParams")]
    lps: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    kind: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct IndType {
    name: u32,
    #[serde(rename = "levelParams")]
    lps: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    #[serde(rename = "numParams")]
    num_params: u64,
    #[serde(rename = "numIndices")]
    num_indices: u64,
    all: Vec<u32>,
    ctors: Vec<u32>,
    #[serde(rename = "numNested")]
    num_nested: u64,
    #[serde(rename = "isRec")]
    is_rec: bool,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
    #[serde(rename = "isReflexive")]
    is_reflexive: bool,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Ctor {
    name: u32,
    #[serde(rename = "levelParams")]
    lps: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    induct: u32,
    cidx: u64,
    #[serde(rename = "numParams")]
    num_params: u64,
    #[serde(rename = "numFields")]
    num_fields: u64,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    ctor: u32,
    nfields: u64,
    rhs: u32,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rec {
    name: u32,
    #[serde(rename = "levelParams")]
    lps: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    all: Vec<u32>,
    #[serde(rename = "numParams")]
    num_params: u64,
    #[serde(rename = "numIndices")]
    num_indices: u64,
    #[serde(rename = "numMotives")]
    num_motives: u64,
    #[serde(rename = "numMinors")]
    num_minors: u64,
    rules: Vec<Rule>,
    k: bool,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct IndD {
    types: Vec<IndType>,
    ctors: Vec<Ctor>,
    recs: Vec<Rec>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Line {
    #[serde(rename = "in")]
    i_n: Option<u32>,
    il: Option<u32>,
    ie: Option<u32>,
    #[serde(rename = "str")]
    name_str: Option<NameStr>,
    num: Option<NameNum>,
    succ: Option<u32>,
    max: Option<[u32; 2]>,
    imax: Option<[u32; 2]>,
    param: Option<u32>,
    bvar: Option<u64>,
    sort: Option<u32>,
    #[serde(rename = "const")]
    cnst: Option<ConstE>,
    app: Option<AppE>,
    lam: Option<BinderE>,
    #[serde(rename = "forallE")]
    forall_e: Option<BinderE>,
    #[serde(rename = "letE")]
    let_e: Option<LetE>,
    proj: Option<ProjE>,
    #[serde(rename = "natVal")]
    nat_val: Option<String>,
    #[serde(rename = "strVal")]
    str_val: Option<String>,
    mdata: Option<MDataE>,
    meta: Option<Value>,
    axiom: Option<AxiomD>,
    def: Option<DefD>,
    thm: Option<ThmD>,
    opaque: Option<OpaqueD>,
    quot: Option<QuotD>,
    inductive: Option<IndD>,
}

// ---------------------------------------------------------------- fingerprinting one chunk

struct Chunk {
    names: Vec<Fp>,
    levels: Vec<Fp>,
    exprs: Vec<Fp>,
    entries: Vec<(Fp, u8, Fp)>,
    seen: HashSet<Fp>,
    line_no: u64,
    meta: Option<Value>,
    /// `inspect` only: names whose parts are printed as they go by.
    watch: HashSet<Fp>,
    /// Every constant name the chunk refers to, by role: [0] in expressions (`const`, a projection's structure);
    /// [1] in inductive blocks (a type's `all` and constructors, a constructor's inductive, a recursor's `all` and
    /// rule constructors); [2] in the `all` list of a definition, theorem or opaque (the other members of a
    /// mutual block: names only, which the kernel does not use to check or reduce anything). A chunk is closed
    /// when each name of roles 0 and 1 is also declared in it (`seen`); role 2 is reported, not required.
    refs: [HashSet<Fp>; 3],
    /// Per expression: the constant it names (`const`, or a projection's structure), or NONE; and its children.
    /// Used only to list, per declaration, the declarations of this chunk it uses (`uses`, for axiom tracking).
    ex: Vec<(u32, [u32; 3])>,
    /// Per entry (same order as `entries`): the expressions it consists of (type, value, recursor rules).
    roots: Vec<Vec<u32>>,
}

const NONE: u32 = u32::MAX;

fn parse_uint(b: &[u8], pos: &mut usize) -> Option<u64> {
    let start = *pos;
    let mut v: u64 = 0;
    while *pos < b.len() && b[*pos].is_ascii_digit() {
        v = v.checked_mul(10)?.checked_add((b[*pos] - b'0') as u64)?;
        *pos += 1;
    }
    // no leading zeros, so the fast path accepts exactly what a JSON parser would
    if *pos == start || (b[start] == b'0' && *pos - start > 1) {
        None
    } else {
        Some(v)
    }
}
fn eat(b: &[u8], pos: &mut usize, lit: &[u8]) -> bool {
    if b[*pos..].starts_with(lit) {
        *pos += lit.len();
        true
    } else {
        false
    }
}
/// The whole line is exactly `{"app":{"arg":A,"fn":F},"ie":I}`. Returns (fn, arg, ie).
fn fast_app(b: &[u8]) -> Option<(u32, u32, u32)> {
    let mut p = 0;
    if !eat(b, &mut p, b"{\"app\":{\"arg\":") {
        return None;
    }
    let arg = parse_uint(b, &mut p)?;
    if !eat(b, &mut p, b",\"fn\":") {
        return None;
    }
    let f = parse_uint(b, &mut p)?;
    if !eat(b, &mut p, b"},\"ie\":") {
        return None;
    }
    let ie = parse_uint(b, &mut p)?;
    if !eat(b, &mut p, b"}") || p != b.len() {
        return None;
    }
    Some((u32::try_from(f).ok()?, u32::try_from(arg).ok()?, u32::try_from(ie).ok()?))
}

impl Chunk {
    fn new() -> Chunk {
        Chunk {
            names: vec![anon()],
            levels: vec![Hs::new(0x10).fin()],
            exprs: Vec::new(),
            entries: Vec::new(),
            seen: HashSet::new(),
            line_no: 0,
            meta: None,
            watch: HashSet::new(),
            refs: [HashSet::new(), HashSet::new(), HashSet::new()],
            ex: Vec::new(),
            roots: Vec::new(),
        }
    }
    fn push_e(&mut self, h: Fp, c: u32, kids: [u32; 3]) {
        self.exprs.push(h);
        self.ex.push((c, kids));
    }
    /// For every entry, the entries of this chunk whose names its expressions mention (sorted, without repeats).
    /// One depth-first walk per entry over the shared expression graph, with stamps instead of fresh sets.
    fn uses(&self) -> Vec<Vec<u32>> {
        let mut at: HashMap<Fp, u32> = HashMap::with_capacity(self.entries.len());
        for (i, (nh, _, _)) in self.entries.iter().enumerate() {
            at.insert(*nh, i as u32);
        }
        let name_entry: Vec<u32> = self.names.iter().map(|h| at.get(h).copied().unwrap_or(NONE)).collect();
        let mut mark = vec![0u32; self.ex.len()];
        let mut emark = vec![0u32; self.entries.len()];
        let mut out = Vec::with_capacity(self.entries.len());
        let mut stack: Vec<u32> = Vec::new();
        for (i, roots) in self.roots.iter().enumerate() {
            let stamp = i as u32 + 1;
            let mut mine: Vec<u32> = Vec::new();
            stack.extend(roots.iter().copied());
            while let Some(e) = stack.pop() {
                let e = e as usize;
                if mark[e] == stamp {
                    continue;
                }
                mark[e] = stamp;
                let (c, kids) = self.ex[e];
                if c != NONE {
                    let j = name_entry[c as usize];
                    if j != NONE && emark[j as usize] != stamp {
                        emark[j as usize] = stamp;
                        mine.push(j);
                    }
                }
                for k in kids {
                    if k != NONE {
                        stack.push(k);
                    }
                }
            }
            mine.sort_unstable();
            out.push(mine);
        }
        out
    }
    fn refer(&mut self, role: usize, names: &[u32]) {
        for i in names {
            let h = *self.n(*i);
            self.refs[role].insert(h);
        }
    }
    /// Names of one role the chunk refers to but does not declare, in hash order.
    fn unresolved(&self, role: usize) -> Vec<Fp> {
        let mut v: Vec<Fp> = self.refs[role].iter().filter(|h| !self.seen.contains(*h)).copied().collect();
        v.sort();
        v
    }
    fn note(&self, name: u32, kind: &str, lps: &[u32], ty: u32, value: Option<u32>, extra: String) {
        if self.watch.contains(self.n(name)) {
            println!(
                "{}",
                json!({"name_hash": hex(self.n(name)), "kind": kind, "level_params": self.ns(lps).iter().map(|f| hex(&f[..6])).collect::<Vec<_>>(),
                       "type": hex(&self.e(ty)[..12]), "value": value.map(|v| hex(&self.e(v)[..12])), "extra": extra})
            );
        }
    }
    fn bad(&self, why: &str) -> ! {
        die(format!("line {}: {}", self.line_no, why))
    }
    fn n(&self, i: u32) -> &Fp {
        self.names.get(i as usize).unwrap_or_else(|| self.bad("name index not yet defined"))
    }
    fn l(&self, i: u32) -> &Fp {
        self.levels.get(i as usize).unwrap_or_else(|| self.bad("level index not yet defined"))
    }
    fn e(&self, i: u32) -> &Fp {
        self.exprs.get(i as usize).unwrap_or_else(|| self.bad("expr index not yet defined"))
    }
    fn ns(&self, v: &[u32]) -> Vec<Fp> {
        v.iter().map(|i| *self.n(*i)).collect()
    }
    /// What a declaration states: its name, universe parameters and type.
    fn stmt(&self, name: u32, lps: &[u32], ty: u32) -> Fp {
        Hs::new(0x40).fp(self.n(name)).fps(&self.ns(lps)).fp(self.e(ty)).fin()
    }
    fn entry(&mut self, name: u32, class: u8, fp: Fp, roots: Vec<u32>) {
        let nh = *self.n(name);
        if !self.seen.insert(nh) {
            self.bad("a name is declared twice in this chunk");
        }
        self.entries.push((nh, class, fp));
        self.roots.push(roots);
    }

    fn line(&mut self, b: &[u8]) {
        self.line_no += 1;
        if let Some((f, arg, ie)) = fast_app(b) {
            if ie as usize != self.exprs.len() {
                self.bad("expr index out of sequence");
            }
            let h = Hs::new(0x23).fp(self.e(f)).fp(self.e(arg)).fin();
            self.push_e(h, NONE, [f, arg, NONE]);
            return;
        }
        let l: Line = match serde_json::from_slice(b) {
            Ok(l) => l,
            Err(e) => self.bad(&format!("not a well-formed export line: {}", e)),
        };
        let payloads = [
            l.name_str.is_some(), l.num.is_some(),
            l.succ.is_some(), l.max.is_some(), l.imax.is_some(), l.param.is_some(),
            l.bvar.is_some(), l.sort.is_some(), l.cnst.is_some(), l.app.is_some(), l.lam.is_some(), l.forall_e.is_some(),
            l.let_e.is_some(), l.proj.is_some(), l.nat_val.is_some(), l.str_val.is_some(), l.mdata.is_some(),
            l.meta.is_some(), l.axiom.is_some(), l.def.is_some(), l.thm.is_some(), l.opaque.is_some(), l.quot.is_some(), l.inductive.is_some(),
        ];
        if payloads.iter().filter(|x| **x).count() != 1 {
            self.bad("a line must carry exactly one item");
        }
        let which = payloads.iter().position(|x| *x).unwrap();
        let want = match which {
            0..=1 => (true, false, false),
            2..=5 => (false, true, false),
            6..=16 => (false, false, true),
            _ => (false, false, false),
        };
        if (l.i_n.is_some(), l.il.is_some(), l.ie.is_some()) != want {
            self.bad("index key does not match the item");
        }
        if want.0 && l.i_n != Some(self.names.len() as u32) {
            self.bad("name index out of sequence");
        }
        if want.1 && l.il != Some(self.levels.len() as u32) {
            self.bad("level index out of sequence");
        }
        if want.2 && l.ie != Some(self.exprs.len() as u32) {
            self.bad("expr index out of sequence");
        }

        if let Some(x) = l.name_str {
            let h = name_step_str(self.n(x.pre), &x.str);
            self.names.push(h);
        } else if let Some(x) = l.num {
            let h = name_step_num(self.n(x.pre), x.i);
            self.names.push(h);
        } else if let Some(a) = l.succ {
            let h = Hs::new(0x11).fp(self.l(a)).fin();
            self.levels.push(h);
        } else if let Some([a, b]) = l.max {
            let h = Hs::new(0x12).fp(self.l(a)).fp(self.l(b)).fin();
            self.levels.push(h);
        } else if let Some([a, b]) = l.imax {
            let h = Hs::new(0x13).fp(self.l(a)).fp(self.l(b)).fin();
            self.levels.push(h);
        } else if let Some(a) = l.param {
            let h = Hs::new(0x14).fp(self.n(a)).fin();
            self.levels.push(h);
        } else if let Some(i) = l.bvar {
            self.push_e(Hs::new(0x20).u(i).fin(), NONE, [NONE; 3]);
        } else if let Some(a) = l.sort {
            let h = Hs::new(0x21).fp(self.l(a)).fin();
            self.push_e(h, NONE, [NONE; 3]);
        } else if let Some(c) = l.cnst {
            let us: Vec<Fp> = c.us.iter().map(|i| *self.l(*i)).collect();
            let h = Hs::new(0x22).fp(self.n(c.name)).fps(&us).fin();
            self.push_e(h, c.name, [NONE; 3]);
            self.refer(0, &[c.name]);
        } else if let Some(a) = l.app {
            let h = Hs::new(0x23).fp(self.e(a.f)).fp(self.e(a.arg)).fin();
            self.push_e(h, NONE, [a.f, a.arg, NONE]);
        // Bound-variable names, binder kinds and the `nondep` hint are NOT part of a fingerprint. No kernel
        // looks at them, and lean4export itself does not fix them: it prints one expression for all that
        // differ only in these (Lean's `==` on expressions ignores them), so which names a file shows depends
        // on the order things were exported in. The fields are still parsed and must be well formed.
        } else if let Some(x) = l.lam {
            let _ = (self.n(x.name), x.bi);
            let h = Hs::new(0x24).fp(self.e(x.ty)).fp(self.e(x.body)).fin();
            self.push_e(h, NONE, [x.ty, x.body, NONE]);
        } else if let Some(x) = l.forall_e {
            let _ = (self.n(x.name), x.bi);
            let h = Hs::new(0x25).fp(self.e(x.ty)).fp(self.e(x.body)).fin();
            self.push_e(h, NONE, [x.ty, x.body, NONE]);
        } else if let Some(x) = l.let_e {
            let _ = (self.n(x.name), x.nondep);
            let h = Hs::new(0x26).fp(self.e(x.ty)).fp(self.e(x.value)).fp(self.e(x.body)).fin();
            self.push_e(h, NONE, [x.ty, x.value, x.body]);
        } else if let Some(x) = l.proj {
            let h = Hs::new(0x27).fp(self.n(x.type_name)).u(x.idx).fp(self.e(x.st)).fin();
            self.push_e(h, x.type_name, [x.st, NONE, NONE]);
            self.refer(0, &[x.type_name]);
        } else if let Some(s) = l.nat_val {
            self.push_e(Hs::new(0x28).s(&s).fin(), NONE, [NONE; 3]);
        } else if let Some(s) = l.str_val {
            self.push_e(Hs::new(0x29).s(&s).fin(), NONE, [NONE; 3]);
        } else if let Some(m) = l.mdata {
            let h = Hs::new(0x2a).fp(self.e(m.expr)).s(&m.data.to_string()).fin();
            self.push_e(h, NONE, [m.expr, NONE, NONE]);
        } else if let Some(m) = l.meta {
            if self.meta.is_some() || self.line_no != 1 {
                self.bad("the meta line must come first, once");
            }
            self.meta = Some(m);
        } else if let Some(d) = l.axiom {
            if d.is_unsafe {
                self.bad("unsafe axiom");
            }
            let fp = self.stmt(d.name, &d.lps, d.ty);
            self.entry(d.name, C_AXIOM, fp, vec![d.ty]);
        } else if let Some(d) = l.thm {
            // A theorem's identity is its statement: the kernel has checked the proof, and any proof will do.
            let _ = (self.e(d.value), self.ns(&d.all));
            self.refer(2, &d.all);
            self.note(d.name, "thm", &d.lps, d.ty, Some(d.value), String::new());
            let fp = self.stmt(d.name, &d.lps, d.ty);
            self.entry(d.name, C_THM, fp, vec![d.ty, d.value]);
        } else if let Some(d) = l.def {
            self.note(d.name, "def", &d.lps, d.ty, Some(d.value), format!("hints {} safety {} all {:?}", d.hints, d.safety, self.ns(&d.all).iter().map(|f| hex(&f[..6])).collect::<Vec<_>>()));
            let fp = Hs::new(0x41)
                .fp(&self.stmt(d.name, &d.lps, d.ty))
                .fp(self.e(d.value))
                .s(&d.hints.to_string())
                .s(&d.safety)
                .fps(&self.ns(&d.all))
                .fin();
            self.entry(d.name, C_DEF, fp, vec![d.ty, d.value]);
            self.refer(2, &d.all);
        } else if let Some(d) = l.opaque {
            let fp = Hs::new(0x42).fp(&self.stmt(d.name, &d.lps, d.ty)).fp(self.e(d.value)).u(d.is_unsafe as u64).fps(&self.ns(&d.all)).fin();
            self.entry(d.name, C_OPAQUE, fp, vec![d.ty, d.value]);
            self.refer(2, &d.all);
        } else if let Some(d) = l.quot {
            let fp = Hs::new(0x43).fp(&self.stmt(d.name, &d.lps, d.ty)).s(&d.kind).fin();
            self.entry(d.name, C_QUOT, fp, vec![d.ty]);
        } else if let Some(d) = l.inductive {
            // One fingerprint for the whole block; each member is that fingerprint plus its position.
            let mut parts: Vec<Fp> = Vec::new();
            for t in &d.types {
                parts.push(
                    Hs::new(0x45)
                        .fp(&self.stmt(t.name, &t.lps, t.ty))
                        .u(t.num_params)
                        .u(t.num_indices)
                        .fps(&self.ns(&t.all))
                        .fps(&self.ns(&t.ctors))
                        .u(t.num_nested)
                        .u(t.is_rec as u64)
                        .u(t.is_unsafe as u64)
                        .u(t.is_reflexive as u64)
                        .fin(),
                );
            }
            for c in &d.ctors {
                parts.push(
                    Hs::new(0x46)
                        .fp(&self.stmt(c.name, &c.lps, c.ty))
                        .fp(self.n(c.induct))
                        .u(c.cidx)
                        .u(c.num_params)
                        .u(c.num_fields)
                        .u(c.is_unsafe as u64)
                        .fin(),
                );
            }
            for r in &d.recs {
                let mut h = Hs::new(0x47)
                    .fp(&self.stmt(r.name, &r.lps, r.ty))
                    .fps(&self.ns(&r.all))
                    .u(r.num_params)
                    .u(r.num_indices)
                    .u(r.num_motives)
                    .u(r.num_minors)
                    .u(r.k as u64)
                    .u(r.is_unsafe as u64)
                    .u(r.rules.len() as u64);
                for rule in &r.rules {
                    h = h.fp(self.n(rule.ctor)).u(rule.nfields).fp(self.e(rule.rhs));
                }
                parts.push(h.fin());
            }
            for t in &d.types {
                self.refer(1, &t.all);
                self.refer(1, &t.ctors);
            }
            for c in &d.ctors {
                self.refer(1, &[c.induct]);
            }
            for r in &d.recs {
                self.refer(1, &r.all);
                for rule in &r.rules {
                    self.refer(1, &[rule.ctor]);
                }
            }
            let block = Hs::new(0x44).u(d.types.len() as u64).u(d.ctors.len() as u64).u(d.recs.len() as u64).fps(&parts).fin();
            let member = |class: u8, i: usize| Hs::new(0x48).fp(&block).u(class as u64).u(i as u64).fin();
            for (i, t) in d.types.iter().enumerate() {
                self.entry(t.name, C_IND, member(C_IND, i), vec![t.ty]);
            }
            for (i, c) in d.ctors.iter().enumerate() {
                self.entry(c.name, C_CTOR, member(C_CTOR, i), vec![c.ty]);
            }
            for (i, r) in d.recs.iter().enumerate() {
                let roots: Vec<u32> = std::iter::once(r.ty).chain(r.rules.iter().map(|x| x.rhs)).collect();
                self.entry(r.name, C_REC, member(C_REC, i), roots);
            }
        }
    }
}

fn max_rss(who: libc::c_int) -> u64 {
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    unsafe { libc::getrusage(who, &mut ru) };
    let v = ru.ru_maxrss as u64;
    if cfg!(target_os = "macos") {
        v
    } else {
        v * 1024
    }
}

fn file_blake3(p: &str) -> String {
    let mut h = blake3::Hasher::new();
    let mut f = File::open(p).unwrap_or_else(|e| die(format!("{}: {}", p, e)));
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f.read(&mut buf).unwrap_or_else(|e| die(format!("{}: {}", p, e)));
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    hex(h.finalize().as_bytes())
}

/// Parse nanoda's verdict. Only "Checked N declarations with no [typechecker] errors" counts.
fn nanoda_checked(stdout: &str) -> Option<u64> {
    if stdout.contains("kipp") {
        return None; // "skipping ..." / "Skipped ...": the kernel left an axiom out
    }
    let rest = stdout.split("Checked ").nth(1)?;
    let (num, tail) = rest.split_once(' ')?;
    if tail.starts_with("declarations with no errors") || tail.starts_with("declarations with no typechecker errors") {
        num.parse().ok()
    } else {
        None
    }
}

fn receipt(chunk_path: &str, out_prefix: &str, nanoda: Option<String>, threads: u32, stack_mb: Option<u64>) -> io::Result<()> {
    let t0 = Instant::now();
    let mut kernel = None;
    if let Some(bin) = &nanoda {
        // The kernel reads the chunk from a pipe fed by this process, so it sees exactly the bytes
        // that are fingerprinted here. All axioms are let in: deciding which are legitimate is join's job.
        let mut cfg = json!({
            "use_stdin": true, "num_threads": threads,
            "unsafe_permit_all_axioms": true, "unpermitted_axiom_hard_error": false,
            "nat_extension": true, "string_extension": true, "print_success_message": true
        });
        if let Some(mb) = stack_mb {
            cfg["stack_size_bytes"] = json!(mb * 1024 * 1024);
        }
        let cfg_path = format!("{}.kernel.json", out_prefix);
        std::fs::write(&cfg_path, cfg.to_string())?;
        let child = Command::new(bin).arg(&cfg_path).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::inherit()).spawn()?;
        kernel = Some((child, cfg));
    }
    let mut to_kernel = kernel.as_mut().map(|(c, _)| BufWriter::with_capacity(1 << 20, c.stdin.take().unwrap()));
    let mut kernel_pipe_broken = false;

    let mut c = Chunk::new();
    let mut hasher = blake3::Hasher::new();
    let mut reader = BufReader::with_capacity(1 << 24, File::open(chunk_path)?);
    let mut buf: Vec<u8> = Vec::with_capacity(1 << 16);
    let mut bytes = 0u64;
    loop {
        buf.clear();
        let n = reader.read_until(b'\n', &mut buf)?;
        if n == 0 {
            break;
        }
        bytes += n as u64;
        hasher.update(&buf);
        if let Some(w) = to_kernel.as_mut() {
            if !kernel_pipe_broken && w.write_all(&buf).is_err() {
                kernel_pipe_broken = true; // the kernel quit early; its exit status will say why
            }
        }
        let mut line = &buf[..];
        while line.last() == Some(&b'\n') || line.last() == Some(&b'\r') {
            line = &line[..line.len() - 1];
        }
        if line.is_empty() {
            die(format!("line {}: empty line", c.line_no + 1));
        }
        c.line(line);
    }
    if let Some(mut w) = to_kernel.take() {
        let _ = w.flush();
        drop(w); // end of input for the kernel
    }
    let hash_secs = t0.elapsed().as_secs_f64();

    let kernel_json = match kernel {
        None => Value::Null,
        Some((child, cfg)) => {
            let out = child.wait_with_output()?;
            let stdout = String::from_utf8_lossy(&out.stdout).to_string();
            let checked = nanoda_checked(&stdout);
            let ok = out.status.success() && !kernel_pipe_broken && checked == Some(c.entries.len() as u64);
            json!({
                "name": "nanoda", "binary_blake3": file_blake3(nanoda.as_ref().unwrap()), "config": cfg,
                "exit": out.status.code(), "declarations_checked": checked, "ok": ok,
                "seconds": t0.elapsed().as_secs_f64(), "peak_rss_bytes": max_rss(libc::RUSAGE_CHILDREN),
                "message": stdout.chars().take(300).collect::<String>(),
            })
        }
    };

    let mut counts = [0u64; 9];
    let mut entries_hasher = blake3::Hasher::new();
    let mut w = BufWriter::new(File::create(format!("{}.bin", out_prefix))?);
    for (nh, class, fp) in &c.entries {
        counts[*class as usize] += 1;
        for part in [&nh[..], &[*class][..], &fp[..]] {
            w.write_all(part)?;
            entries_hasher.update(part);
        }
    }
    w.flush()?;
    let classes: serde_json::Map<String, Value> = (1..9).map(|i| (CLASS_NAMES[i].to_string(), json!(counts[i]))).collect();
    // What each declaration uses, for `join`'s per-target axioms: entry i -> entries of this chunk (u32 count, then
    // u32 indices into this chunk's entries, little-endian), in a file bound to this receipt by its digest.
    let t_uses = Instant::now();
    let uses = c.uses();
    let mut uses_hasher = blake3::Hasher::new();
    let mut uw = BufWriter::new(File::create(format!("{}.uses.bin", out_prefix))?);
    let mut uses_total = 0u64;
    for u in &uses {
        let n = (u.len() as u32).to_le_bytes();
        uw.write_all(&n)?;
        uses_hasher.update(&n);
        for j in u {
            let b = j.to_le_bytes();
            uw.write_all(&b)?;
            uses_hasher.update(&b);
        }
        uses_total += u.len() as u64;
    }
    uw.flush()?;
    let un: Vec<Vec<Fp>> = (0..3).map(|r| c.unresolved(r)).collect();
    let required: Vec<&Fp> = un[0].iter().chain(un[1].iter()).collect();
    let first = |v: &[Fp]| v.iter().take(10).map(|h| hex(h)).collect::<Vec<_>>();
    let header = json!({
        "format": "splitcheck-receipt/1",
        "chunk": {"file": Path::new(chunk_path).file_name().map(|s| s.to_string_lossy().to_string()), "bytes": bytes, "lines": c.line_no, "blake3": hex(hasher.finalize().as_bytes())},
        "export_meta": c.meta,
        // ties the header to its entries file, so the two cannot be mixed up with another attempt's
        "entries": c.entries.len(), "entries_blake3": hex(entries_hasher.finalize().as_bytes()), "classes": classes,
        "primitives": {"names": c.names.len() - 1, "levels": c.levels.len() - 1, "exprs": c.exprs.len()},
        "kernel": kernel_json,
        // closedness, for joins without a kernel (`join --no-kernel` refuses a chunk with any unresolved name)
        "references": {
            "names": c.refs.iter().map(|r| r.len()).sum::<usize>(),
            "unresolved": required.len(), "unresolved_first": required.iter().take(10).map(|h| hex(&h[..8])).collect::<Vec<_>>(),
            "unresolved_by_role": {"expressions": first(&un[0]), "inductive_blocks": first(&un[1]), "mutual_lists": first(&un[2])},
            "unresolved_counts": [un[0].len(), un[1].len(), un[2].len()],
        },
        "uses": {"entries": uses.len(), "links": uses_total, "blake3": hex(uses_hasher.finalize().as_bytes()), "seconds": t_uses.elapsed().as_secs_f64()},
        "bookkeeper": {"hash_seconds": hash_secs, "peak_rss_bytes": max_rss(libc::RUSAGE_SELF)},
    });
    std::fs::write(format!("{}.json", out_prefix), serde_json::to_string_pretty(&header)?)?;
    println!("{}", header);
    if header["kernel"].is_object() && header["kernel"]["ok"] != json!(true) {
        std::process::exit(1);
    }
    Ok(())
}

// ---------------------------------------------------------------- join

fn read_entries(path: &str, row: usize) -> Vec<u8> {
    let b = std::fs::read(path).unwrap_or_else(|e| die(format!("{}: {}", path, e)));
    if b.len() % row != 0 {
        die(format!("{}: truncated", path));
    }
    b
}

struct AxiomReach {
    words: usize,
    scc_of: Vec<usize>,
    scc_masks: Vec<u64>,
    scc_known: Vec<bool>,
    axiom_labels: Vec<String>,
}

impl AxiomReach {
    fn build(
        gname: &[Fp],
        adj: &[Option<Vec<u32>>],
        table: &HashMap<Fp, (u8, Fp, u32)>,
        permitted: &[String],
        permitted_h: &HashMap<Fp, String>,
    ) -> AxiomReach {
        let mut axiom_labels: Vec<String> = Vec::new();
        let mut label_idx: HashMap<String, usize> = HashMap::new();
        for p in permitted {
            if !label_idx.contains_key(p) {
                let idx = axiom_labels.len();
                axiom_labels.push(p.clone());
                label_idx.insert(p.clone(), idx);
            }
        }
        for (h, (cls, _, _)) in table {
            if *cls == C_AXIOM {
                let lbl = permitted_h.get(h).cloned().unwrap_or_else(|| hex(&h[..8]));
                if !label_idx.contains_key(&lbl) {
                    let idx = axiom_labels.len();
                    axiom_labels.push(lbl.clone());
                    label_idx.insert(lbl, idx);
                }
            }
        }
        let words = axiom_labels.len().div_ceil(64).max(1);
        let n = gname.len();
        let mut disc = vec![0u32; n];
        let mut low = vec![0u32; n];
        let mut on_stack = vec![false; n];
        let mut scc_of = vec![usize::MAX; n];
        let mut scc_masks: Vec<u64> = Vec::new();
        let mut scc_known: Vec<bool> = Vec::new();
        let mut tarjan_stack: Vec<u32> = Vec::new();
        let mut call_stack: Vec<(u32, usize)> = Vec::new();
        let mut timer = 0u32;

        for start in 0..n {
            if disc[start] != 0 {
                continue;
            }
            call_stack.push((start as u32, 0));
            while let Some((u, edge_idx)) = call_stack.pop() {
                let ui = u as usize;
                if edge_idx == 0 && disc[ui] == 0 {
                    timer += 1;
                    disc[ui] = timer;
                    low[ui] = timer;
                    on_stack[ui] = true;
                    tarjan_stack.push(u);
                }
                let edges = adj[ui].as_deref().unwrap_or(&[]);
                if edge_idx > 0 {
                    let prev_v = edges[edge_idx - 1] as usize;
                    if on_stack[prev_v] {
                        low[ui] = low[ui].min(low[prev_v]);
                    }
                }
                if edge_idx < edges.len() {
                    call_stack.push((u, edge_idx + 1));
                    let v = edges[edge_idx];
                    let vi = v as usize;
                    if disc[vi] == 0 {
                        call_stack.push((v, 0));
                    } else if on_stack[vi] {
                        low[ui] = low[ui].min(disc[vi]);
                    }
                } else if low[ui] == disc[ui] {
                    let scc_id = scc_known.len();
                    let mut mask = vec![0u64; words];
                    let mut known = true;
                    let mut members: Vec<usize> = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        let wi = w as usize;
                        on_stack[wi] = false;
                        scc_of[wi] = scc_id;
                        members.push(wi);
                        if w == u {
                            break;
                        }
                    }
                    for &wi in &members {
                        let h = gname[wi];
                        match table.get(&h) {
                            Some((C_AXIOM, _, _)) => {
                                let lbl = permitted_h.get(&h).cloned().unwrap_or_else(|| hex(&h[..8]));
                                if let Some(&bit) = label_idx.get(&lbl) {
                                    mask[bit / 64] |= 1u64 << (bit % 64);
                                }
                            }
                            Some(_) => match &adj[wi] {
                                Some(es) => {
                                    for &nb in es {
                                        let nbi = nb as usize;
                                        let child_scc = scc_of[nbi];
                                        if child_scc != scc_id {
                                            known &= scc_known[child_scc];
                                            let base = child_scc * words;
                                            for k in 0..words {
                                                mask[k] |= scc_masks[base + k];
                                            }
                                        }
                                    }
                                }
                                None => known = false,
                            },
                            None => known = false,
                        }
                    }
                    scc_masks.extend_from_slice(&mask);
                    scc_known.push(known);
                }
            }
        }
        AxiomReach { words, scc_of, scc_masks, scc_known, axiom_labels }
    }

    fn query(&self, g: Option<u32>) -> (std::collections::BTreeSet<String>, bool) {
        let mut out = std::collections::BTreeSet::new();
        let Some(gid_u) = g else {
            return (out, false);
        };
        let scc = self.scc_of[gid_u as usize];
        let base = scc * self.words;
        for (bit, lbl) in self.axiom_labels.iter().enumerate() {
            if (self.scc_masks[base + bit / 64] & (1u64 << (bit % 64))) != 0 {
                out.insert(lbl.clone());
            }
        }
        (out, self.scc_known[scc])
    }
}

fn load_targets_list(inline_targets: &[String], targets_file: Option<&str>) -> io::Result<Vec<String>> {
    let mut seen: HashSet<String> = HashSet::new();
    let mut out: Vec<String> = Vec::new();
    for t in inline_targets {
        let s = t.trim();
        if !s.is_empty() && seen.insert(s.to_string()) {
            out.push(s.to_string());
        }
    }
    if let Some(path) = targets_file {
        let text = std::fs::read_to_string(path)?;
        for raw in text.lines() {
            let s = raw.trim();
            if s.is_empty() || s.starts_with('#') {
                continue;
            }
            if seen.insert(s.to_string()) {
                out.push(s.to_string());
            }
        }
    }
    Ok(out)
}

/// Per-target axioms (`refuse_for_targets`, `require_target_axioms`, `all_theorems`): every receipt also lists, per entry, the
/// entries of its chunk that the entry's expressions mention (`<prefix>.uses.bin`, bound by digest). join keeps,
/// for each name, the list of its HOME entry (the chunk where it entered the table), translated to names. From a
/// target (or every `C_THM` under `--all-theorems`) it resolves reachable axioms via Tarjan SCC condensation; a stub
/// (an axiom standing for a theorem proved earlier) is followed into the theorem's own home, and a repeated definition
/// into its first, identical copy. The permitted axioms reached are the target's axioms; a target that reaches one of
/// `refuse_for_targets` (default `sorryAx`) is refused.
/// If some entry on the way has no list (a receipt from before this existed), the target's axioms are unknown:
/// reported as such, and refused only with `require_target_axioms`.
#[allow(clippy::too_many_arguments)]
fn join_inner(
    prefixes: &[String],
    permitted: &[String],
    out: &str,
    report_path: &str,
    targets: &[String],
    need_kernel: bool,
    refuse_for_targets: &[String],
    require_target_axioms: bool,
    all_theorems: bool,
) -> io::Result<(bool, Value)> {
    let permitted_h: HashMap<Fp, String> = permitted.iter().map(|n| (name_hash_of(n), n.clone())).collect();
    let mut table: HashMap<Fp, (u8, Fp, u32)> = HashMap::new();
    let mut reason: Option<String> = None;
    let (mut stubs, mut repeats, mut kernel_secs, mut kernel_rss, mut checked_total, mut bytes_total) = (0u64, 0u64, 0f64, 0u64, 0u64, 0u64);
    let mut axioms_used: Vec<String> = Vec::new();
    let mut chunk_hashes: Vec<String> = Vec::new();
    let mut unbound = 0u64;
    // per-target axioms: global ids of names, and the uses list of each name's home entry (by global id)
    let mut gid: HashMap<Fp, u32> = HashMap::new();
    let mut gname: Vec<Fp> = Vec::new();
    let mut adj: Vec<Option<Vec<u32>>> = Vec::new();
    let mut chunks_without_uses = 0u64;

    'chunks: for (ci, prefix) in prefixes.iter().enumerate() {
        let ci = ci as u32;
        let header: Value = serde_json::from_str(&std::fs::read_to_string(format!("{}.json", prefix))?)?;
        if header["format"] != json!("splitcheck-receipt/1") {
            reason = Some(format!("chunk {}: not a receipt", ci));
            break;
        }
        let rows = read_entries(&format!("{}.bin", prefix), ENTRY);
        if header["entries"].as_u64() != Some((rows.len() / ENTRY) as u64) {
            reason = Some(format!("chunk {}: receipt header and entries disagree", ci));
            break;
        }
        match header["entries_blake3"].as_str() {
            Some(want) if want != hex(blake3::hash(&rows).as_bytes()) => {
                reason = Some(format!("chunk {}: the entries file is not the one this receipt was written with", ci));
                break;
            }
            Some(_) => {}
            None => unbound += 1, // a receipt from before headers carried the digest
        }
        if need_kernel && (header["kernel"]["ok"] != json!(true) || header["kernel"]["declarations_checked"] != header["entries"]) {
            reason = Some(format!("chunk {}: no kernel acceptance on record", ci));
            break;
        }
        // Without a kernel nothing else makes the table closed (every name an expression or an inductive block refers
        // to is in it), and `compare` relies on closed tables. A kernel that accepted the chunk has resolved every
        // reference it uses itself. Mutual-block lists of definitions and theorems are reported, not required (see
        // `Chunk::refs`): they name partners, not meaning, and lean4export leaves out partners nothing uses.
        if !need_kernel && header["references"]["unresolved"] != json!(0) {
            reason = Some(match header["references"]["unresolved"].as_u64() {
                Some(n) => format!("chunk {}: refers to {} name(s) it does not declare (first: {})", ci, n, header["references"]["unresolved_first"]),
                None => format!("chunk {}: receipt does not record its references", ci),
            });
            break;
        }
        kernel_secs += header["kernel"]["seconds"].as_f64().unwrap_or(0.0);
        kernel_rss = kernel_rss.max(header["kernel"]["peak_rss_bytes"].as_u64().unwrap_or(0));
        checked_total += header["entries"].as_u64().unwrap_or(0);
        bytes_total += header["chunk"]["bytes"].as_u64().unwrap_or(0);
        chunk_hashes.push(header["chunk"]["blake3"].as_str().unwrap_or("").to_string());

        // What each entry of this chunk uses (entries of this chunk): mandatory on every receipt so axiom
        // reachability is never fail-open when `uses` metadata is stripped or omitted.
        let n_entries = rows.len() / ENTRY;
        let Some(want) = header["uses"]["blake3"].as_str() else {
            chunks_without_uses += 1;
            reason = Some(format!("chunk {}: receipt has no uses digest", ci));
            break;
        };
        let Ok(b) = std::fs::read(format!("{}.uses.bin", prefix)) else {
            chunks_without_uses += 1;
            reason = Some(format!("chunk {}: missing uses file", ci));
            break;
        };
        if hex(blake3::hash(&b).as_bytes()) != want {
            reason = Some(format!("chunk {}: the uses file is not the one this receipt was written with", ci));
            break;
        }
        let mut v: Vec<Vec<u32>> = Vec::with_capacity(n_entries);
        let mut p = 0usize;
        let rd = |p: &mut usize| -> Option<u32> {
            let x = b.get(*p..*p + 4)?;
            *p += 4;
            Some(u32::from_le_bytes(x.try_into().unwrap()))
        };
        let mut bad = false;
        for _ in 0..n_entries {
            let Some(n) = rd(&mut p) else { bad = true; break };
            let mut u = Vec::with_capacity(n.min(1 << 20) as usize);
            for _ in 0..n {
                match rd(&mut p) {
                    Some(j) if (j as usize) < n_entries => u.push(j),
                    _ => {
                        bad = true;
                        break;
                    }
                }
            }
            if bad {
                break;
            }
            v.push(u);
        }
        if bad || p != b.len() {
            reason = Some(format!("chunk {}: malformed uses file", ci));
            break;
        }
        let uses: Option<Vec<Vec<u32>>> = Some(v);

        // Decide on the whole chunk before letting any of it into the table.
        let mut fresh: Vec<(Fp, u8, Fp, usize)> = Vec::new();
        let mut in_chunk: HashSet<Fp> = HashSet::new();
        for (li, r) in rows.chunks(ENTRY).enumerate() {
            let name: Fp = r[0..32].try_into().unwrap();
            let class = r[32];
            let fp: Fp = r[33..65].try_into().unwrap();
            if !in_chunk.insert(name) {
                reason = Some(format!("chunk {}: name {} declared twice", ci, hex(&name[..8])));
                break 'chunks;
            }
            let known = table.get(&name);
            let verdict: Result<bool, String> = match (class, known) {
                (C_AXIOM, _) if permitted_h.contains_key(&name) => match known {
                    None => Ok(true),
                    Some((C_AXIOM, f, _)) if *f == fp => Ok(false),
                    Some(_) => Err("permitted axiom clashes with an earlier declaration of that name".into()),
                },
                // An axiom that is not on the permitted list must be the statement of an already proven theorem.
                (C_AXIOM, Some((C_THM, f, home))) if *f == fp && *home < ci => {
                    stubs += 1;
                    Ok(false)
                }
                (C_AXIOM, Some((C_THM, _, _))) => Err("assumed statement differs from the theorem proved earlier".into()),
                (C_AXIOM, _) => Err("axiom that is neither permitted nor the statement of an earlier proven theorem".into()),
                (C_THM, None) => Ok(true),
                (C_THM, Some((C_THM, f, _))) if *f == fp => Ok(false), // proved again: harmless
                (C_THM, Some(_)) => Err("theorem clashes with an earlier declaration of that name".into()),
                (C_DEF | C_OPAQUE | C_QUOT | C_IND | C_CTOR | C_REC, None) => Ok(true),
                (C_DEF | C_OPAQUE | C_QUOT | C_IND | C_CTOR | C_REC, Some((c0, f, _))) if *c0 == class && *f == fp => {
                    repeats += 1;
                    Ok(false)
                }
                (C_DEF | C_OPAQUE | C_QUOT | C_IND | C_CTOR | C_REC, Some(_)) => Err("declaration differs from the earlier one of that name".into()),
                _ => Err(format!("unknown class {}", class)),
            };
            match verdict {
                Ok(true) => fresh.push((name, class, fp, li)),
                Ok(false) => {}
                Err(why) => {
                    reason = Some(format!("chunk {}: {} (name hash {})", ci, why, hex(&name[..8])));
                    break 'chunks;
                }
            }
        }
        let id_of = |h: &Fp, gid: &mut HashMap<Fp, u32>, gname: &mut Vec<Fp>, adj: &mut Vec<Option<Vec<u32>>>| -> u32 {
            *gid.entry(*h).or_insert_with(|| {
                gname.push(*h);
                adj.push(None);
                (gname.len() - 1) as u32
            })
        };
        for (name, class, fp, li) in fresh {
            if class == C_AXIOM {
                axioms_used.push(permitted_h[&name].clone());
            }
            table.insert(name, (class, fp, ci));
            if let Some(u) = &uses {
                let g = id_of(&name, &mut gid, &mut gname, &mut adj);
                let list: Vec<u32> = u[li].iter().map(|j| {
                    let h: Fp = rows[*j as usize * ENTRY..*j as usize * ENTRY + 32].try_into().unwrap();
                    id_of(&h, &mut gid, &mut gname, &mut adj)
                }).collect();
                adj[g as usize] = Some(list);
            }
        }
    }

    let mut counts = [0u64; 9];
    let mut w = BufWriter::new(File::create(out)?);
    for (name, (class, fp, home)) in &table {
        counts[*class as usize] += 1;
        w.write_all(name)?;
        w.write_all(&[*class])?;
        w.write_all(fp)?;
        w.write_all(&home.to_le_bytes())?;
    }
    w.flush()?;
    // One fingerprint for the whole accepted library: every name with its kind and fingerprint, in name order.
    // It does not depend on how the library was cut into chunks, so two runs can be compared at a glance.
    let mut rows: Vec<(&Fp, u8, &Fp)> = table.iter().map(|(n, (c, f, _))| (n, *c, f)).collect();
    rows.sort();
    let mut digest = Hs::new(0x60).u(rows.len() as u64);
    for (n, c, f) in rows {
        digest = digest.fp(n).u(c as u64).fp(f);
    }
    let table_digest = hex(&digest.fin());
    let reach = AxiomReach::build(&gname, &adj, &table, permitted, &permitted_h);
    let mut target_rows = Vec::new();
    let mut refused_targets: Vec<Value> = Vec::new();
    let mut targets_ok = true;
    let mut target_problems: Vec<String> = Vec::new();
    let count_walk = targets.len() <= 1000;
    for (ti, t) in targets.iter().enumerate() {
        let th = name_hash_of(t);
        match table.get(&th) {
            Some((class, fp, home)) => {
                if *class != C_THM {
                    targets_ok = false;
                    if refused_targets.len() < 50 {
                        refused_targets.push(json!({"target": t, "reason": format!("not a theorem (kind {})", CLASS_NAMES[*class as usize]), "axioms": Value::Null}));
                    }
                    target_problems.push(format!("target {} is {}, not thm", t, CLASS_NAMES[*class as usize]));
                }
                let (axs, known) = reach.query(gid.get(&th).copied());
                let mut seen_n = 0u64;
                if count_walk {
                    let mut visited: HashSet<u32> = HashSet::new();
                    let mut stack: Vec<u32> = gid.get(&th).copied().into_iter().collect();
                    while let Some(g) = stack.pop() {
                        if !visited.insert(g) {
                            continue;
                        }
                        seen_n += 1;
                        let h = gname[g as usize];
                        if !matches!(table.get(&h), Some((C_AXIOM, _, _))) {
                            if let Some(v) = &adj[g as usize] {
                                stack.extend(v.iter().copied());
                            }
                        }
                    }
                }
                let refused: Vec<String> = refuse_for_targets.iter().filter(|a| axs.contains(*a)).cloned().collect();
                if !refused.is_empty() {
                    targets_ok = false;
                    if refused_targets.len() < 50 {
                        refused_targets.push(json!({"target": t, "proved_in_chunk": home, "reason": "refused_axiom", "axioms": refused}));
                    }
                    if target_problems.len() < 20 {
                        target_problems.push(format!("target {} depends on {:?}", t, refused));
                    }
                }
                if !known && (require_target_axioms || !refuse_for_targets.is_empty()) {
                    targets_ok = false;
                    if refused_targets.len() < 50 {
                        refused_targets.push(json!({"target": t, "proved_in_chunk": home, "reason": "unknown_axioms", "axioms": Value::Null}));
                    }
                    if target_problems.len() < 20 {
                        target_problems.push(format!("target {}: its axioms are unknown (a receipt without a uses list)", t));
                    }
                }
                if ti < 1000 {
                    target_rows.push(json!({"name": t, "kind": CLASS_NAMES[*class as usize], "statement_fingerprint": hex(fp), "proved_in_chunk": home,
                                            "axioms": if known { json!(axs) } else { Value::Null }, "axioms_known": known, "declarations_reached": seen_n}));
                }
            }
            None => {
                targets_ok = false;
                if refused_targets.len() < 50 {
                    refused_targets.push(json!({"target": t, "reason": "missing", "axioms": Value::Null}));
                }
                if ti < 1000 {
                    target_rows.push(json!({"name": t, "kind": null}));
                }
            }
        }
    }

    let mut all_thm_checked = 0u64;
    let mut all_thm_refused = 0u64;
    let mut all_thm_unknown = 0u64;
    if all_theorems {
        let mut thms: Vec<(u32, Fp)> = table
            .iter()
            .filter_map(|(nh, (cls, _, home))| if *cls == C_THM { Some((*home, *nh)) } else { None })
            .collect();
        thms.sort_unstable();
        for (home, nh) in thms {
            all_thm_checked += 1;
            let (axs, known) = reach.query(gid.get(&nh).copied());
            let refused: Vec<String> = refuse_for_targets.iter().filter(|a| axs.contains(*a)).cloned().collect();
            if !refused.is_empty() {
                all_thm_refused += 1;
                targets_ok = false;
                let tag = format!("name_hash:{}", hex(&nh[..16]));
                if refused_targets.len() < 50 {
                    refused_targets.push(json!({"target": tag, "proved_in_chunk": home, "reason": "refused_axiom", "axioms": refused}));
                }
                if target_problems.len() < 20 {
                    target_problems.push(format!("theorem {} (chunk {}) depends on {:?}", hex(&nh[..8]), home, refused));
                }
            }
            if !known && require_target_axioms {
                all_thm_unknown += 1;
                targets_ok = false;
                let tag = format!("name_hash:{}", hex(&nh[..16]));
                if refused_targets.len() < 50 {
                    refused_targets.push(json!({"target": tag, "proved_in_chunk": home, "reason": "unknown_axioms", "axioms": Value::Null}));
                }
                if target_problems.len() < 20 {
                    target_problems.push(format!("theorem {} (chunk {}): axioms unknown", hex(&nh[..8]), home));
                }
            }
        }
    }

    axioms_used.sort();
    let accepted = reason.is_none() && targets_ok;
    let mut all = blake3::Hasher::new();
    for h in &chunk_hashes {
        all.update(h.as_bytes());
    }
    let classes: serde_json::Map<String, Value> = (1..9).map(|i| (CLASS_NAMES[i].to_string(), json!(counts[i]))).collect();
    let report = json!({
        "format": "splitcheck-table/1",
        "verdict": if accepted { "accepted" } else { "rejected" },
        "reason": reason.or(if targets_ok { None } else if !target_problems.is_empty() { Some(target_problems.join("; ")) } else { Some("a target is missing or is not a proven theorem".to_string()) }),
        "target_axioms": {"refused_for_targets": refuse_for_targets, "required": require_target_axioms, "chunks_without_uses": chunks_without_uses},
        "chunks_without_uses": chunks_without_uses,
        "refused_targets": refused_targets,
        "all_theorems": {"enabled": all_theorems, "theorems_checked": all_thm_checked, "refused_count": all_thm_refused, "unknown_axioms_count": all_thm_unknown},
        "chunks": prefixes.len(), "chunks_digest": hex(all.finalize().as_bytes()),
        "names": table.len(), "table_digest": table_digest, "classes": classes,
        "axioms": axioms_used, "permitted_axioms": permitted,
        "assumed_statements_matched": stubs, "repeated_definitions_matched": repeats,
        "closed_by": if need_kernel { "kernel" } else { "reference check" },
        "kernel": {"required": need_kernel, "declarations_checked_in_all_chunks": checked_total, "seconds_summed": kernel_secs, "peak_rss_bytes_max": kernel_rss},
        "chunk_bytes_total": bytes_total, "receipts_without_entries_digest": unbound,
        "targets_total": targets.len(),
        "targets_truncated": targets.len() > 1000,
        "targets": target_rows,
    });
    std::fs::write(report_path, serde_json::to_string_pretty(&report)?)?;
    Ok((accepted, report))
}

#[allow(clippy::too_many_arguments)]
fn join(
    prefixes: &[String],
    permitted: &[String],
    out: &str,
    report_path: &str,
    targets: &[String],
    need_kernel: bool,
    refuse_for_targets: &[String],
    require_target_axioms: bool,
    all_theorems: bool,
) -> io::Result<()> {
    let (accepted, report) = join_inner(prefixes, permitted, out, report_path, targets, need_kernel, refuse_for_targets, require_target_axioms, all_theorems)?;
    println!("{}", report);
    if !accepted {
        std::process::exit(1);
    }
    Ok(())
}

// ---------------------------------------------------------------- compare

fn load_table(path: &str) -> HashMap<Fp, (u8, Fp)> {
    read_entries(path, ROW).chunks(ROW).map(|r| (r[0..32].try_into().unwrap(), (r[32], r[33..65].try_into().unwrap()))).collect()
}

/// What `--solution-closed-over-challenge` adds to `compare` (see there).
struct Closed {
    allow_tables: Vec<String>,
    extras_of: Vec<String>,
}

/// Does the solution table prove the targets with the meaning the challenge table gives them?
///
/// Always: every challenge constant the solution also has is identical (class and fingerprint), and each target
/// is a theorem with the same statement fingerprint on both sides. That is enough when the challenge table is
/// closed: every constant a challenge declaration mentions is in it. Every table `join` accepts is closed: with a
/// kernel because the kernel resolved every reference, without one (`--no-kernel`) because join refuses a chunk
/// whose receipt records a name it refers to but does not declare (each chunk carries what it depends on).
/// Why that is enough: a target's statement mentions names only; each is in the closed challenge table, hence
/// (the solution's table being closed too) in both tables and identical; their own types and values mention
/// names only, and so on. Everything the statement reaches is the challenge's own constant, unchanged.
///
/// `closed` (`--solution-closed-over-challenge`) was written for no-kernel challenge tables before join checked
/// their references; it is stricter than needed and refuses helpers Lean makes on demand. Then EVERY solution constant must be
///   (a) in the challenge under the same name hash, with identical class and fingerprint; or, only if the
///       challenge has no constant of that name hash at all,
///   (b) a stepper extra: `<t>._step_<k>` or `<t>._val_<k>` (Lean's `Name.str t s!"_step_{k}"`) for a `t` in
///       `extras_of` and 0 <= k <= the number of solution constants; or
///   (c) identical (class and fingerprint) to the constant of that name in one of the `allow_tables`; or
///   (d) a theorem that is not a target (e.g. the equation lemmas `f.eq_1`, `f.eq_def` Lean makes on demand when
///       the stepper unfolds `f`; the challenge never asked for them).
/// (d) is sound because a theorem adds no definitional content: its type is a proposition (the checker refuses
/// a theorem whose type is not `Prop`; nanoda 7aa17cf, src/tc.rs, "Theorem type ... must be `Prop`"), so it cannot stand
/// where data or a `Prop`-valued definition stands (`Prop` itself is not a proposition), and wherever a theorem
/// constant appears inside a definition or a statement it is a proof, which the kernel treats as irrelevant
/// (kernel terms carry every type argument explicitly, so nothing is inferred from a proof's statement).
/// Why that is enough. The solution table must be the table of a join that required the kernel and accepted
/// (the caller's duty, as for any solution; the same for each allow table), so it is closed: everything a
/// target's statement mentions, directly or through the types and values of what it mentions, is in it.
/// Fingerprints refer to other constants by name only, so the statement's meaning is fixed by those reachable
/// constants, and by (a)-(c) each of them is the challenge's own constant unchanged, or a stepper extra, or a
/// kernel-checked library constant unchanged, or, by (d), a proof. A name the challenge's exporter dropped can therefore not be
/// filled in by the solution with a meaning of its choosing, and the targets' statements mean in the solution
/// exactly what they mean in the challenge.
/// Residual risk. (b): an author who names a constant of their own `<t>._step_<k>` or `<t>._val_<k>` and uses
/// it in a target's statement, while the challenge's exporter also drops it; the solution could then supply a
/// different one. (c): a name of the allowed library is read with the library's meaning; an original
/// declaration of the same name that the exporter dropped would be read that way too (Lean refuses two
/// declarations of one name in one environment, and the solution's join refuses two different ones).
fn compare(challenge: &str, solution: &str, targets: &[String], permitted: &[String], challenge_only: &[String], closed: Option<&Closed>) -> io::Result<()> {
    let (c, s) = (load_table(challenge), load_table(solution));
    let permitted_h: HashSet<Fp> = permitted.iter().map(|n| name_hash_of(n)).collect();
    let skip: HashSet<Fp> = challenge_only.iter().map(|n| name_hash_of(n)).collect();
    let target_h: HashSet<Fp> = targets.iter().map(|n| name_hash_of(n)).collect();
    let mut problems: Vec<String> = Vec::new();
    let (mut same_defs, mut same_stmts) = (0u64, 0u64);
    for (name, (class, fp)) in &c {
        if skip.contains(name) {
            continue; // e.g. sorryAx: the challenge states its theorems without proving them
        }
        match (*class, s.get(name)) {
            (C_AXIOM, Some((C_AXIOM, f))) if f == fp && permitted_h.contains(name) => same_defs += 1,
            (C_THM, Some((C_THM, f))) if f == fp => same_stmts += 1,
            (C_DEF | C_OPAQUE | C_QUOT | C_IND | C_CTOR | C_REC, Some((c2, f))) if *c2 == *class && f == fp => same_defs += 1,
            (_, None) if !target_h.contains(name) => {} // not used by the solution at all: nothing to disagree about
            (_, other) => problems.push(format!("{} {}: solution has {}", CLASS_NAMES[*class as usize], hex(&name[..8]), other.map(|x| CLASS_NAMES[x.0 as usize]).unwrap_or("nothing"))),
        }
    }
    let mut rows = Vec::new();
    for t in targets {
        let h = name_hash_of(t);
        let ok = matches!((c.get(&h), s.get(&h)), (Some((C_THM, a)), Some((C_THM, b))) if a == b);
        if !ok {
            problems.push(format!("target {} is not a theorem with the same statement on both sides", t));
        }
        rows.push(json!({"name": t, "proved_with_challenge_statement": ok, "statement_fingerprint": s.get(&h).map(|x| hex(&x.1))}));
    }
    let mut closed_report: Option<Value> = None;
    if let Some(cl) = closed {
        let allow: Vec<HashMap<Fp, (u8, Fp)>> = cl.allow_tables.iter().map(|p| load_table(p)).collect();
        let k_max = s.len() as u64;
        let mut extras: HashSet<Fp> = HashSet::with_capacity(cl.extras_of.len() * 2 * (s.len() + 1));
        for t in &cl.extras_of {
            let th = name_hash_of(t);
            for k in 0..=k_max {
                extras.insert(name_step_str(&th, &format!("_step_{}", k)));
                extras.insert(name_step_str(&th, &format!("_val_{}", k)));
            }
        }
        let (mut same, mut differs, mut stepper_extras, mut library, mut unexplained) = (0u64, 0u64, 0u64, 0u64, 0u64);
        let mut extra_theorems = 0u64;
        let mut extra_theorem_hashes: Vec<String> = Vec::new();
        for (name, entry) in &s {
            let kind = CLASS_NAMES.get(entry.0 as usize).copied().unwrap_or("unknown");
            match c.get(name) {
                Some(e) if e == entry => same += 1, // (a)
                Some(_) => {
                    differs += 1;
                    problems.push(format!("solution {} {}: differs from the challenge's constant of that name", kind, hex(&name[..8])));
                }
                None if extras.contains(name) => stepper_extras += 1, // (b)
                None if allow.iter().any(|t| t.get(name) == Some(entry)) => library += 1, // (c)
                None if entry.0 == C_THM && !target_h.contains(name) => {
                    extra_theorems += 1; // (d)
                    if extra_theorem_hashes.len() < 50 {
                        extra_theorem_hashes.push(hex(name));
                    }
                }
                None => {
                    unexplained += 1;
                    problems.push(format!("solution constant {} {} not in challenge, not a stepper extra, not in an allowed library", kind, hex(&name[..8])));
                }
            }
        }
        closed_report = Some(json!({
            "solution_constants": s.len(), "same_as_challenge": same, "differs_from_challenge": differs,
            "stepper_extras": stepper_extras, "allowed_library": library, "extra_theorems": extra_theorems, "extra_theorem_name_hashes": extra_theorem_hashes, "unexplained": unexplained,
            "extras_of": cl.extras_of, "extra_index_max": k_max,
            "allow_tables": cl.allow_tables, "allow_table_names": allow.iter().map(|t| t.len()).collect::<Vec<_>>(),
        }));
    }
    let ok = problems.is_empty();
    let mut report = json!({
        "format": "splitcheck-compare/1", "verdict": if ok { "accepted" } else { "rejected" },
        "challenge_names": c.len(), "solution_names": s.len(),
        "identical_definitions": same_defs, "identical_statements": same_stmts,
        "targets": rows, "problems": problems.iter().take(50).collect::<Vec<_>>(), "problem_count": problems.len(),
    });
    if let Some(x) = closed_report {
        report["solution_closed_over_challenge"] = x;
    }
    println!("{}", serde_json::to_string_pretty(&report)?);
    if !ok {
        std::process::exit(1);
    }
    Ok(())
}

// ---------------------------------------------------------------- main

fn flag(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1).cloned())
}
fn list(args: &[String], name: &str) -> Vec<String> {
    flag(args, name).map(|s| s.split(',').filter(|x| !x.is_empty()).map(|x| x.to_string()).collect()).unwrap_or_default()
}
/// Arguments that are neither a flag nor a flag's value.
fn positional(args: &[String], flags_with_value: &[&str], bare_flags: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if flags_with_value.contains(&args[i].as_str()) {
            i += 2;
        } else if bare_flags.contains(&args[i].as_str()) {
            i += 1;
        } else {
            out.push(args[i].clone());
            i += 1;
        }
    }
    out
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = "usage:\n  bookkeeper receipt <chunk.ndjson> --out <prefix> [--nanoda <bin> --threads N --stack-mb M]\n  bookkeeper join --permitted a,b,c --out table.bin --report report.json [--targets x,y] [--targets-file path]\n                [--all-theorems] [--no-kernel] [--refuse-for-targets sorryAx (implies target axiom check)] [--require-target-axioms] <prefix>...\n  bookkeeper compare --challenge c.bin --solution s.bin --targets x,y --permitted a,b,c [--challenge-only sorryAx]\n                     [--solution-closed-over-challenge [--allow-table lib.bin]... [--extras-of x,y]]\n  bookkeeper name-hash <Dotted.Name>";
    let rest = if args.is_empty() { &args[..] } else { &args[1..] };
    let r = match args.first().map(|s| s.as_str()) {
        Some("receipt") => {
            let pos = positional(rest, &["--out", "--nanoda", "--threads", "--stack-mb"], &[]);
            if pos.len() != 1 {
                die(usage.into());
            }
            let out = flag(rest, "--out").unwrap_or_else(|| die(usage.into()));
            let threads = flag(rest, "--threads").and_then(|s| s.parse().ok()).unwrap_or(4);
            receipt(&pos[0], &out, flag(rest, "--nanoda"), threads, flag(rest, "--stack-mb").and_then(|s| s.parse().ok()))
        }
        Some("join") => {
            let pos = positional(
                rest,
                &["--permitted", "--out", "--report", "--targets", "--targets-file", "--refuse-for-targets"],
                &["--no-kernel", "--require-target-axioms", "--all-theorems"],
            );
            let out = flag(rest, "--out").unwrap_or_else(|| die(usage.into()));
            let report = flag(rest, "--report").unwrap_or_else(|| die(usage.into()));
            let refuse = if rest.iter().any(|a| a == "--refuse-for-targets") { list(rest, "--refuse-for-targets") } else { vec!["sorryAx".to_string()] };
            let targets = load_targets_list(&list(rest, "--targets"), flag(rest, "--targets-file").as_deref()).unwrap_or_else(|e| die(format!("--targets-file: {}", e)));
            join(
                &pos,
                &list(rest, "--permitted"),
                &out,
                &report,
                &targets,
                !rest.iter().any(|a| a == "--no-kernel"),
                &refuse,
                rest.iter().any(|a| a == "--require-target-axioms"),
                rest.iter().any(|a| a == "--all-theorems"),
            )
        }
        Some("compare") => {
            let g = |n: &str| flag(rest, n).unwrap_or_else(|| die(usage.into()));
            let has = |n: &str| rest.iter().any(|a| a == n);
            let targets = list(rest, "--targets");
            // --allow-table may be given several times; each is followed by one path
            let allow_tables: Vec<String> = rest.windows(2).filter(|w| w[0] == "--allow-table").map(|w| w[1].clone()).collect();
            if rest.iter().filter(|a| *a == "--allow-table").count() != allow_tables.len() {
                die(usage.into());
            }
            let closed = if has("--solution-closed-over-challenge") {
                Some(Closed { allow_tables, extras_of: if has("--extras-of") { list(rest, "--extras-of") } else { targets.clone() } })
            } else if has("--allow-table") || has("--extras-of") {
                die("--allow-table and --extras-of only mean something with --solution-closed-over-challenge".into())
            } else {
                None
            };
            compare(&g("--challenge"), &g("--solution"), &targets, &list(rest, "--permitted"), &list(rest, "--challenge-only"), closed.as_ref())
        }
        Some("inspect") => {
            // bookkeeper inspect <file.ndjson> --names A.b,C.d : the parts of those declarations' fingerprints
            let pos = positional(rest, &["--names"], &[]);
            let mut c = Chunk::new();
            c.watch = list(rest, "--names").iter().map(|n| name_hash_of(n)).collect();
            let mut reader = BufReader::with_capacity(1 << 24, File::open(&pos[0]).unwrap_or_else(|e| die(format!("{}", e))));
            let mut buf: Vec<u8> = Vec::new();
            loop {
                buf.clear();
                if reader.read_until(b'\n', &mut buf).unwrap_or(0) == 0 {
                    break;
                }
                while buf.last() == Some(&b'\n') || buf.last() == Some(&b'\r') {
                    buf.pop();
                }
                c.line(&buf);
            }
            Ok(())
        }
        Some("name-hash") if rest.len() == 1 => {
            println!("{}", hex(&name_hash_of(&rest[0])));
            Ok(())
        }
        _ => die(usage.into()),
    };
    if let Err(e) = r {
        die(format!("{}", e));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(tag: &str) -> std::path::PathBuf {
        let p = std::env::temp_dir().join(format!("bk-test-{}-{}-{}", tag, std::process::id(), std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
        std::fs::create_dir_all(&p).unwrap();
        p
    }

    #[test]
    fn fast_app_and_nanoda_verdict_rules() {
        assert_eq!(fast_app(b"{\"app\":{\"arg\":2,\"fn\":1},\"ie\":3}"), Some((1, 2, 3)));
        assert_eq!(fast_app(b"{\"app\":{\"arg\":02,\"fn\":1},\"ie\":3}"), None);
        assert_eq!(nanoda_checked("Checked 42 declarations with no errors\n"), Some(42));
        assert_eq!(nanoda_checked("Checked 42 declarations with no typechecker errors\n"), Some(42));
        assert_eq!(nanoda_checked("Skipped foo\nChecked 42 declarations with no errors\n"), None);
    }

    #[test]
    fn binder_invariance_and_name_hashing() {
        let h1 = name_hash_of("_private.Mod.0.foo");
        let h2 = name_step_str(&name_step_num(&name_step_str(&name_step_str(&anon(), "_private"), "Mod"), 0), "foo");
        assert_eq!(h1, h2);

        let mk_chunk = |bname: &str, bi: &str, nondep: bool| -> Fp {
            let mut c = Chunk::new();
            c.line(b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}");
            c.line(format!("{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{}\"}}}}", bname).as_bytes());
            c.line(b"{\"in\":2,\"str\":{\"pre\":0,\"str\":\"d\"}}");
            c.line(b"{\"ie\":0,\"sort\":0}");
            c.line(b"{\"ie\":1,\"bvar\":0}");
            c.line(format!("{{\"ie\":2,\"forallE\":{{\"name\":1,\"type\":0,\"body\":0,\"binderInfo\":\"{}\"}}}}", bi).as_bytes());
            c.line(format!("{{\"ie\":3,\"lam\":{{\"name\":1,\"type\":0,\"body\":1,\"binderInfo\":\"{}\"}}}}", bi).as_bytes());
            c.line(format!("{{\"ie\":4,\"letE\":{{\"name\":1,\"type\":2,\"value\":3,\"body\":1,\"nondep\":{}}}}}", nondep).as_bytes());
            c.line(b"{\"def\":{\"name\":2,\"levelParams\":[],\"type\":2,\"value\":4,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[2]}}");
            c.entries[0].2
        };
        assert_eq!(mk_chunk("x", "default", false), mk_chunk("y", "implicit", true));
    }

    #[test]
    fn join_detects_uses_forgery_hidden_sorry_and_all_theorems() {
        let dir = temp_dir("join");
        let c0 = dir.join("c0.ndjson");
        let c1 = dir.join("c1.ndjson");

        // Chunk 0: declares permitted axioms `propext` and `sorryAx`, proves `clean_lem` (using `propext`)
        // and `tainted_lem` (using `sorryAx`).
        std::fs::write(
            &c0,
            concat!(
                "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
                "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n",
                "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"clean_lem\"}}\n",
                "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"tainted_lem\"}}\n",
                "{\"ie\":0,\"sort\":0}\n",
                "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
                "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
                "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
                "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
                "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":0,\"value\":1,\"all\":[3]}}\n",
                "{\"thm\":{\"name\":4,\"levelParams\":[],\"type\":0,\"value\":2,\"all\":[4]}}\n",
            ),
        )
        .unwrap();

        // Chunk 1: assumes `clean_lem` and `tainted_lem` as axiom stubs (no `sorryAx` in chunk 1!),
        // proves `good_goal` from `clean_lem` and `bad_goal` from `tainted_lem`.
        std::fs::write(
            &c1,
            concat!(
                "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"clean_lem\"}}\n",
                "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"tainted_lem\"}}\n",
                "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"good_goal\"}}\n",
                "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"bad_goal\"}}\n",
                "{\"ie\":0,\"sort\":0}\n",
                "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
                "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
                "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
                "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
                "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":0,\"value\":1,\"all\":[3]}}\n",
                "{\"thm\":{\"name\":4,\"levelParams\":[],\"type\":0,\"value\":2,\"all\":[4]}}\n",
            ),
        )
        .unwrap();

        let p0 = dir.join("r0").to_string_lossy().to_string();
        let p1 = dir.join("r1").to_string_lossy().to_string();
        receipt(c0.to_str().unwrap(), &p0, None, 1, None).unwrap();
        receipt(c1.to_str().unwrap(), &p1, None, 1, None).unwrap();

        let permitted = vec!["propext".to_string(), "sorryAx".to_string()];
        let refuse = vec!["sorryAx".to_string()];
        let tbl = dir.join("t.bin").to_string_lossy().to_string();
        let rep = dir.join("rep.json").to_string_lossy().to_string();

        // 1. Checking only `good_goal` passes.
        let (ok1, r1) = join_inner(&[p0.clone(), p1.clone()], &permitted, &tbl, &rep, &[String::from("good_goal")], false, &refuse, true, false).unwrap();
        assert!(ok1, "good_goal should pass: {}", r1);

        // 2. Checking `bad_goal` catches hidden `sorryAx` through chunk 0's `tainted_lem` stub!
        let (ok2, r2) = join_inner(&[p0.clone(), p1.clone()], &permitted, &tbl, &rep, &[String::from("bad_goal")], false, &refuse, true, false).unwrap();
        assert!(!ok2);
        assert_eq!(r2["verdict"], json!("rejected"));
        assert!(!r2["refused_targets"].as_array().unwrap().is_empty());

        // 3. `--all-theorems` with NO named targets catches `tainted_lem` and `bad_goal`!
        let (ok3, r3) = join_inner(&[p0.clone(), p1.clone()], &permitted, &tbl, &rep, &[], false, &refuse, true, true).unwrap();
        assert!(!ok3);
        assert_eq!(r3["all_theorems"]["theorems_checked"], json!(4));
        assert_eq!(r3["all_theorems"]["refused_count"], json!(2));

        // 4. `--targets-file` catches non-standard `propext` if `refuse` includes `propext`.
        let tf = dir.join("targets.txt");
        std::fs::write(&tf, "# target list\ngood_goal\n").unwrap();
        let loaded = load_targets_list(&[], tf.to_str()).unwrap();
        let (ok4, _) = join_inner(&[p0.clone(), p1.clone()], &permitted, &tbl, &rep, &loaded, false, &[String::from("propext")], true, false).unwrap();
        assert!(!ok4);

        // 5. Stripping `uses` from the receipt header or deleting `.uses.bin` is rejected even without `require_target_axioms`!
        let p1_no_header = dir.join("r1_no_uses").to_string_lossy().to_string();
        for ext in [".json", ".bin", ".uses.bin"] {
            std::fs::copy(format!("{}{}", p1, ext), format!("{}{}", p1_no_header, ext)).unwrap();
        }
        let mut hdr_val: Value = serde_json::from_slice(&std::fs::read(format!("{}.json", p1_no_header)).unwrap()).unwrap();
        hdr_val.as_object_mut().unwrap().remove("uses");
        std::fs::write(format!("{}.json", p1_no_header), serde_json::to_vec(&hdr_val).unwrap()).unwrap();
        let (ok5a, r5a) = join_inner(&[p0.clone(), p1_no_header.clone()], &permitted, &tbl, &rep, &[String::from("bad_goal")], false, &refuse, false, false).unwrap();
        assert!(!ok5a);
        assert_eq!(r5a["verdict"], json!("rejected"));
        assert!(r5a["reason"].as_str().unwrap().contains("receipt has no uses digest"));

        let p1_no_file = dir.join("r1_missing_uses_file").to_string_lossy().to_string();
        for ext in [".json", ".bin"] {
            std::fs::copy(format!("{}{}", p1, ext), format!("{}{}", p1_no_file, ext)).unwrap();
        }
        let (ok5b, r5b) = join_inner(&[p0.clone(), p1_no_file], &permitted, &tbl, &rep, &[String::from("bad_goal")], false, &refuse, false, false).unwrap();
        assert!(!ok5b);
        assert!(r5b["reason"].as_str().unwrap().contains("missing uses file"));

        // 6. Forging `<prefix>.uses.bin` fails digest verification!
        let uses_p1 = format!("{}.uses.bin", p1);
        let mut raw_uses = std::fs::read(&uses_p1).unwrap();
        raw_uses[0] ^= 0xff;
        std::fs::write(&uses_p1, &raw_uses).unwrap();
        let (ok6, r6) = join_inner(&[p0, p1], &permitted, &tbl, &rep, &[String::from("good_goal")], false, &refuse, false, false).unwrap();
        assert!(!ok6);
        assert!(r6["reason"].as_str().unwrap().contains("uses file is not the one this receipt was written with"));

        // 7. `AxiomReach` propagates `known = false` across dependencies when a node lacks an adjacency list,
        // ensuring the `!known && (require_target_axioms || !refuse_for_targets.is_empty())` guard fails closed.
        let h_lem = name_hash_of("lem_unknown");
        let h_thm = name_hash_of("thm_depends_on_unknown");
        let mut mini_table: HashMap<Fp, (u8, Fp, u32)> = HashMap::new();
        mini_table.insert(h_lem, (C_THM, [1u8; 32], 0));
        mini_table.insert(h_thm, (C_THM, [2u8; 32], 1));
        let mini_gname = vec![h_lem, h_thm];
        let mini_adj: Vec<Option<Vec<u32>>> = vec![None, Some(vec![0])];
        let permitted_h: HashMap<Fp, String> = HashMap::new();
        let reach = AxiomReach::build(&mini_gname, &mini_adj, &mini_table, &permitted, &permitted_h);
        let (_, lem_known) = reach.query(Some(0));
        let (_, thm_known) = reach.query(Some(1));
        assert!(!lem_known);
        assert!(!thm_known);

        let _ = std::fs::remove_dir_all(&dir);
    }
}

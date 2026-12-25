//! splitter — UNTRUSTED.
//!
//! Cuts one big lean4export file (NDJSON, format 3.1) into small standalone export files ("chunks").
//! Each chunk holds a run of consecutive declarations in full, plus what they lean on:
//!   * definitions, inductive types, quotients and real axioms, copied whole;
//!   * theorems and opaques proved elsewhere, as bare statements (written as axioms: "stubs").
//! Any stock kernel can check a chunk on its own. Nothing here is trusted: a wrong split can only make
//! a kernel or the bookkeeper say no.
//!
//!   splitter ingest <export.ndjson | -> <workdir>      one streaming pass, writes fixed-width tables
//!   splitter ingest-modules <list> <workdir>            the same from one export per module (olean-export)
//!   splitter plan   <workdir> --target-nodes N          cut points, as JSON on stdout
//!   splitter emit   <workdir> --lo A --hi B --out F     write the chunk for declarations [A, B)
//!
//! The tables are memory-mapped, so the splitter's own memory stays small however big the export is.

use memmap2::Mmap;
use serde::Deserialize;
use serde_json::value::RawValue;
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::Path;

const T_BVAR: u32 = 0;
const T_SORT: u32 = 1;
const T_CONST: u32 = 2;
const T_APP: u32 = 3;
const T_LAM: u32 = 4;
const T_FORALL: u32 = 5;
const T_LET: u32 = 6;
const T_PROJ: u32 = 7;
const T_NAT: u32 = 8;
const T_STR: u32 = 9;
const T_MDATA: u32 = 10;

const K_AXIOM: u32 = 1;
const K_DEF: u32 = 2;
const K_THM: u32 = 3;
const K_OPAQUE: u32 = 4;
const K_QUOT: u32 = 5;
const K_IND: u32 = 6;

const BINDER_INFO: [&str; 4] = ["default", "implicit", "strictImplicit", "instImplicit"];

/// Constants a kernel may need for literals even when no expression names them.
const SPECIAL_TOP: [&str; 6] = ["Nat", "String", "Char", "List", "Acc", "WellFounded"];
const SPECIAL_SUB: [(&str, &str); 7] = [
    ("String", "ofList"),
    ("String", "mk"),
    ("Char", "ofNat"),
    ("List", "cons"),
    ("List", "nil"),
    ("Nat", "zero"),
    ("Nat", "succ"),
];

// ---------------------------------------------------------------- line shapes

#[derive(Deserialize)]
struct NameStr<'a> {
    pre: u32,
    #[serde(borrow)]
    str: &'a RawValue,
}
#[derive(Deserialize)]
struct NameNum {
    pre: u32,
    i: u64,
}
#[derive(Deserialize)]
struct ConstE {
    name: u32,
    us: Vec<u32>,
}
#[derive(Deserialize)]
struct AppE {
    #[serde(rename = "fn")]
    f: u32,
    arg: u32,
}
#[derive(Deserialize)]
struct BinderE<'a> {
    name: u32,
    #[serde(rename = "type")]
    ty: u32,
    body: u32,
    #[serde(rename = "binderInfo")]
    bi: &'a str,
}
#[derive(Deserialize)]
struct LetE {
    name: u32,
    #[serde(rename = "type")]
    ty: u32,
    value: u32,
    body: u32,
    nondep: bool,
}
#[derive(Deserialize)]
struct ProjE {
    #[serde(rename = "typeName")]
    type_name: u32,
    idx: u32,
    #[serde(rename = "struct")]
    st: u32,
}
#[derive(Deserialize)]
struct MDataE<'a> {
    expr: u32,
    #[serde(borrow)]
    data: &'a RawValue,
}

#[derive(Deserialize)]
struct Line<'a> {
    #[serde(rename = "in")]
    i_n: Option<u32>,
    il: Option<u32>,
    ie: Option<u32>,
    #[serde(borrow, rename = "str")]
    name_str: Option<NameStr<'a>>,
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
    #[serde(borrow)]
    lam: Option<BinderE<'a>>,
    #[serde(borrow, rename = "forallE")]
    forall_e: Option<BinderE<'a>>,
    #[serde(rename = "letE")]
    let_e: Option<LetE>,
    proj: Option<ProjE>,
    #[serde(borrow, rename = "natVal")]
    nat_val: Option<&'a RawValue>,
    #[serde(borrow, rename = "strVal")]
    str_val: Option<&'a RawValue>,
    #[serde(borrow)]
    mdata: Option<MDataE<'a>>,
    #[serde(borrow)]
    meta: Option<&'a RawValue>,
    #[serde(borrow)]
    axiom: Option<&'a RawValue>,
    #[serde(borrow)]
    def: Option<&'a RawValue>,
    #[serde(borrow)]
    thm: Option<&'a RawValue>,
    #[serde(borrow)]
    opaque: Option<&'a RawValue>,
    #[serde(borrow)]
    quot: Option<&'a RawValue>,
    #[serde(borrow)]
    inductive: Option<&'a RawValue>,
}

fn die(msg: String) -> ! {
    eprintln!("splitter: {}", msg);
    std::process::exit(3);
}

// ---------------------------------------------------------------- ingest

fn parse_uint(b: &[u8], pos: &mut usize) -> Option<u64> {
    let start = *pos;
    let mut v: u64 = 0;
    while *pos < b.len() && b[*pos].is_ascii_digit() {
        v = v.checked_mul(10)?.checked_add((b[*pos] - b'0') as u64)?;
        *pos += 1;
    }
    if *pos == start {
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

/// Most lines are applications; read those without a JSON parser. Returns (fn, arg, ie).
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

struct Out {
    w: BufWriter<File>,
}
impl Out {
    fn new(p: &Path) -> io::Result<Out> {
        Ok(Out { w: BufWriter::with_capacity(1 << 23, File::create(p)?) })
    }
    fn u32s(&mut self, v: &[u32]) -> io::Result<()> {
        for x in v {
            self.w.write_all(&x.to_le_bytes())?;
        }
        Ok(())
    }
}

struct IngestOut {
    exprs: Out,
    names: Out,
    levels: Out,
    blob: Out,
    uslists: Out,
    decls: Out,
}
impl IngestOut {
    fn open(work: &Path) -> io::Result<IngestOut> {
        std::fs::create_dir_all(work)?;
        let mut names = Out::new(&work.join("names.bin"))?;
        let mut levels = Out::new(&work.join("levels.bin"))?;
        names.u32s(&[0, 0, 0, 0])?; // index 0: the anonymous name
        levels.u32s(&[0, 0, 0])?; // index 0: level zero
        Ok(IngestOut {
            exprs: Out::new(&work.join("exprs.bin"))?,
            names,
            levels,
            blob: Out::new(&work.join("blob.bin"))?,
            uslists: Out::new(&work.join("uslists.bin"))?,
            decls: Out::new(&work.join("decls.bin"))?,
        })
    }
    fn flush_all(&mut self) -> io::Result<()> {
        for o in [&mut self.exprs, &mut self.names, &mut self.levels, &mut self.blob, &mut self.uslists, &mut self.decls] {
            o.w.flush()?;
        }
        Ok(())
    }
}

fn write_blob_item(blob: &mut Out, blob_off: &mut u64, b: &[u8]) -> io::Result<u64> {
    let off = *blob_off;
    blob.w.write_all(&(u32::try_from(b.len()).expect("blob item over 4 GB")).to_le_bytes())?;
    blob.w.write_all(b)?;
    *blob_off += 4 + b.len() as u64;
    Ok(off)
}

fn finish_ingest_tables(
    work: &Path,
    mut declnames: Vec<(u32, u32, u32)>,
    mut paramlevels: Vec<(u32, u32)>,
    check_dups: bool,
    mut extra_stats: serde_json::Map<String, Value>,
    meta: Option<String>,
    counts: (u64, u64, u32, u32, u32, u32, usize),
    kind_counts: &[u64; 7],
    quot_decls: Vec<u32>,
    special: HashMap<String, u32>,
) -> io::Result<()> {
    declnames.sort();
    if check_dups {
        for w in declnames.windows(2) {
            if w[0].0 == w[1].0 {
                die(format!("name index {} is declared twice (declarations {} and {})", w[0].0, w[0].1, w[1].1));
            }
        }
    }
    let mut dn_out = Out::new(&work.join("declnames.bin"))?;
    for (a, b, c) in &declnames {
        dn_out.u32s(&[*a, *b, *c])?;
    }
    dn_out.w.flush()?;
    paramlevels.sort();
    let mut pl_out = Out::new(&work.join("paramlevels.bin"))?;
    for (a, b) in &paramlevels {
        pl_out.u32s(&[*a, *b])?;
    }
    pl_out.w.flush()?;
    let (lines, bytes_in, n_names, n_levels, n_exprs, n_decls, n_us) = counts;
    extra_stats.insert("meta".into(), json!(meta.unwrap_or_else(|| die("no meta line".into()))));
    extra_stats.insert("lines".into(), json!(lines));
    extra_stats.insert("bytes".into(), json!(bytes_in));
    extra_stats.insert("names".into(), json!(n_names));
    extra_stats.insert("levels".into(), json!(n_levels));
    extra_stats.insert("exprs".into(), json!(n_exprs));
    extra_stats.insert("decl_lines".into(), json!(n_decls));
    extra_stats.insert("declared_names".into(), json!(declnames.len()));
    extra_stats.insert(
        "kinds".into(),
        json!({"axiom": kind_counts[1], "def": kind_counts[2], "thm": kind_counts[3], "opaque": kind_counts[4], "quot": kind_counts[5], "inductive_blocks": kind_counts[6]}),
    );
    extra_stats.insert("quot_decls".into(), json!(quot_decls));
    extra_stats.insert("special".into(), json!(special));
    extra_stats.insert("distinct_level_lists".into(), json!(n_us));
    let stats = Value::Object(extra_stats);
    std::fs::write(work.join("stats.json"), serde_json::to_string_pretty(&stats)?)?;
    println!("{}", stats);
    Ok(())
}

fn ingest(input: &str, work: &Path) -> io::Result<()> {
    let mut io_out = IngestOut::open(work)?;
    let mut reader: Box<dyn BufRead> = if input == "-" {
        Box::new(BufReader::with_capacity(1 << 24, io::stdin().lock()))
    } else {
        Box::new(BufReader::with_capacity(1 << 24, File::open(input)?))
    };
    let exprs = &mut io_out.exprs;
    let names = &mut io_out.names;
    let levels = &mut io_out.levels;
    let blob = &mut io_out.blob;
    let uslists = &mut io_out.uslists;
    let decls = &mut io_out.decls;
    let mut blob_off: u64 = 0;
    let mut us_off: u32 = 0;
    let mut us_map: HashMap<Vec<u32>, u32> = HashMap::new();
    let mut declnames: Vec<(u32, u32, u32)> = Vec::new();
    let mut paramlevels: Vec<(u32, u32)> = Vec::new();
    let mut quot_decls: Vec<u32> = Vec::new();
    let mut special: HashMap<String, u32> = HashMap::new();
    let mut kind_counts = [0u64; 7];
    let (mut n_names, mut n_levels, mut n_exprs, mut n_decls) = (1u32, 1u32, 0u32, 0u32);
    let (mut lines, mut bytes_in) = (0u64, 0u64);
    let mut meta: Option<String> = None;
    let mut buf: Vec<u8> = Vec::with_capacity(1 << 16);

    macro_rules! put_blob {
        ($bytes:expr) => {
            write_blob_item(blob, &mut blob_off, $bytes)?
        };
    }
    macro_rules! expect_idx {
        ($got:expr, $want:expr, $what:expr) => {
            if $got != Some($want) {
                die(format!("line {}: {} index {:?}, expected {} (indices must be dense)", lines, $what, $got, $want));
            }
        };
    }

    loop {
        buf.clear();
        let n = reader.read_until(b'\n', &mut buf)?;
        if n == 0 {
            break;
        }
        bytes_in += n as u64;
        while buf.last() == Some(&b'\n') || buf.last() == Some(&b'\r') {
            buf.pop();
        }
        if buf.is_empty() {
            continue;
        }
        lines += 1;
        if lines % 100_000_000 == 0 {
            eprintln!("ingest: {} M lines, {:.1} GB, {} exprs, {} decls", lines / 1_000_000, bytes_in as f64 / 1e9, n_exprs, n_decls);
        }
        if let Some((f, arg, ie)) = fast_app(&buf) {
            if ie != n_exprs {
                die(format!("line {}: expr index {}, expected {}", lines, ie, n_exprs));
            }
            exprs.u32s(&[T_APP, f, arg, 0])?;
            n_exprs += 1;
            continue;
        }
        let l: Line = match serde_json::from_slice(&buf) {
            Ok(l) => l,
            Err(e) => die(format!("line {}: {}", lines, e)),
        };
        // ---- names
        if let Some(s) = l.name_str {
            expect_idx!(l.i_n, n_names, "name");
            let raw = s.str.get();
            if s.pre == 0 {
                for t in SPECIAL_TOP {
                    if raw.len() == t.len() + 2 && &raw[1..raw.len() - 1] == t {
                        special.insert(t.to_string(), n_names);
                    }
                }
            } else {
                for (a, b) in SPECIAL_SUB {
                    if special.get(a) == Some(&s.pre) && raw.len() == b.len() + 2 && &raw[1..raw.len() - 1] == b {
                        special.insert(format!("{}.{}", a, b), n_names);
                    }
                }
            }
            let off = put_blob!(raw.as_bytes());
            names.u32s(&[1, s.pre, off as u32, (off >> 32) as u32])?;
            n_names += 1;
        } else if let Some(s) = l.num {
            expect_idx!(l.i_n, n_names, "name");
            names.u32s(&[2, s.pre, s.i as u32, (s.i >> 32) as u32])?;
            n_names += 1;
        // ---- levels
        } else if let Some(a) = l.succ {
            expect_idx!(l.il, n_levels, "level");
            levels.u32s(&[1, a, 0])?;
            n_levels += 1;
        } else if let Some([a, b]) = l.max {
            expect_idx!(l.il, n_levels, "level");
            levels.u32s(&[2, a, b])?;
            n_levels += 1;
        } else if let Some([a, b]) = l.imax {
            expect_idx!(l.il, n_levels, "level");
            levels.u32s(&[3, a, b])?;
            n_levels += 1;
        } else if let Some(a) = l.param {
            expect_idx!(l.il, n_levels, "level");
            levels.u32s(&[4, a, 0])?;
            paramlevels.push((a, n_levels));
            n_levels += 1;
        // ---- expressions
        } else if l.ie.is_some() {
            expect_idx!(l.ie, n_exprs, "expr");
            let rec: [u32; 4] = if let Some(i) = l.bvar {
                [T_BVAR, u32::try_from(i).expect("bvar index over u32"), 0, 0]
            } else if let Some(lv) = l.sort {
                [T_SORT, lv, 0, 0]
            } else if let Some(c) = l.cnst {
                let off = match us_map.get(&c.us) {
                    Some(o) => *o,
                    None => {
                        let o = us_off;
                        uslists.u32s(&[c.us.len() as u32])?;
                        uslists.u32s(&c.us)?;
                        us_off += 1 + c.us.len() as u32;
                        us_map.insert(c.us, o);
                        o
                    }
                };
                [T_CONST, c.name, off, 0]
            } else if let Some(a) = l.app {
                [T_APP, a.f, a.arg, 0]
            } else if let Some(b) = l.lam.as_ref().or(l.forall_e.as_ref()) {
                let bi = BINDER_INFO.iter().position(|x| *x == b.bi).unwrap_or_else(|| die(format!("line {}: binderInfo {:?}", lines, b.bi))) as u32;
                let tag = if l.lam.is_some() { T_LAM } else { T_FORALL };
                [tag | (bi << 4), b.name, b.ty, b.body]
            } else if let Some(x) = l.let_e {
                if x.name >= (1 << 27) {
                    die(format!("line {}: more than 2^27 names", lines));
                }
                [T_LET | ((x.nondep as u32) << 4) | (x.name << 5), x.ty, x.value, x.body]
            } else if let Some(p) = l.proj {
                [T_PROJ, p.type_name, p.idx, p.st]
            } else if let Some(v) = l.nat_val {
                let off = put_blob!(v.get().as_bytes());
                [T_NAT, off as u32, (off >> 32) as u32, 0]
            } else if let Some(v) = l.str_val {
                let off = put_blob!(v.get().as_bytes());
                [T_STR, off as u32, (off >> 32) as u32, 0]
            } else if let Some(m) = l.mdata {
                let off = put_blob!(m.data.get().as_bytes());
                [T_MDATA, m.expr, off as u32, (off >> 32) as u32]
            } else {
                die(format!("line {}: unknown expression shape", lines));
            };
            exprs.u32s(&rec)?;
            n_exprs += 1;
        // ---- declarations
        } else if let Some((kind, body)) = [
            (K_AXIOM, l.axiom),
            (K_DEF, l.def),
            (K_THM, l.thm),
            (K_OPAQUE, l.opaque),
            (K_QUOT, l.quot),
            (K_IND, l.inductive),
        ]
        .into_iter()
        .find_map(|(k, b)| b.map(|b| (k, b)))
        {
            let v: Value = serde_json::from_str(body.get()).unwrap_or_else(|e| die(format!("line {}: {}", lines, e)));
            let nm = |x: &Value| x["name"].as_u64().unwrap_or_else(|| die(format!("line {}: declaration without a name", lines))) as u32;
            if kind == K_IND {
                for (role, key) in [(1u32, "types"), (2, "ctors"), (3, "recs")] {
                    for x in v[key].as_array().map(|a| a.as_slice()).unwrap_or(&[]) {
                        declnames.push((nm(x), n_decls, role));
                    }
                }
            } else {
                declnames.push((nm(&v), n_decls, 0));
            }
            if kind == K_QUOT {
                quot_decls.push(n_decls);
            }
            kind_counts[kind as usize] += 1;
            let off = put_blob!(&buf);
            decls.u32s(&[off as u32, (off >> 32) as u32, n_exprs, kind])?;
            n_decls += 1;
        } else if let Some(m) = l.meta {
            meta = Some(format!("{{\"meta\":{}}}", m.get()));
        } else {
            die(format!("line {}: unrecognised line", lines));
        }
    }
    io_out.flush_all()?;
    finish_ingest_tables(
        work,
        declnames,
        paramlevels,
        true,
        serde_json::Map::new(),
        meta,
        (lines, bytes_in, n_names, n_levels, n_exprs, n_decls, us_map.len()),
        &kind_counts,
        quot_decls,
        special,
    )
}

// ---------------------------------------------------------------- ingest, from one export per module

/// Ingest a list of per-module exports (made by olean-export, one module at a time, in import order).
/// Each file numbers its own names, levels and expressions from scratch and leaves the constants of other
/// modules as bare names. Names and levels are interned across files, so a name means the same everywhere;
/// expressions just get an offset per file (the same expression may then exist once per module, and `emit`
/// merges those inside each chunk). Memory: the name table, nothing that grows with the proofs.
fn ingest_modules(list: &str, work: &Path, delete_inputs: bool) -> io::Result<()> {
    let mut io_out = IngestOut::open(work)?;
    let files: Vec<String> = std::fs::read_to_string(list)?.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
    let exprs = &mut io_out.exprs;
    let names = &mut io_out.names;
    let levels = &mut io_out.levels;
    let blob = &mut io_out.blob;
    let uslists = &mut io_out.uslists;
    let decls = &mut io_out.decls;
    let mut blob_off: u64 = 0;
    let mut us_off: u32 = 0;
    let mut us_map: HashMap<Vec<u32>, u32> = HashMap::new();
    let mut name_ix: HashMap<(u32, Vec<u8>), u32> = HashMap::new();
    let mut level_ix: HashMap<[u32; 3], u32> = HashMap::new();
    let mut lit_ix: HashMap<Vec<u8>, u64> = HashMap::new();
    let mut declared: HashSet<u32> = HashSet::new();
    let mut declnames: Vec<(u32, u32, u32)> = Vec::new();
    let mut paramlevels: Vec<(u32, u32)> = Vec::new();
    let mut quot_decls: Vec<u32> = Vec::new();
    let mut kind_counts = [0u64; 7];
    let (mut n_names, mut n_levels, mut n_exprs, mut n_decls) = (1u32, 1u32, 0u32, 0u32);
    let (mut lines, mut bytes_in, mut dup_decls) = (0u64, 0u64, 0u64);
    let mut meta: Option<String> = None;
    let mut buf: Vec<u8> = Vec::with_capacity(1 << 16);

    macro_rules! put_blob {
        ($bytes:expr) => {
            write_blob_item(blob, &mut blob_off, $bytes)?
        };
    }

    let mut module_decls: Vec<[u32; 2]> = Vec::with_capacity(files.len());
    for file in &files {
        let decl_lo = n_decls;
        let mut reader = BufReader::with_capacity(1 << 22, File::open(file)?);
        let mut nmap: Vec<u32> = vec![0];
        let mut lmap: Vec<u32> = vec![0];
        let ebase = n_exprs;
        let mut local_exprs = 0u32;
        let mut fline = 0u64;
        macro_rules! bad {
            ($($a:tt)*) => { die(format!("{} line {}: {}", file, fline, format!($($a)*))) };
        }
        macro_rules! gn {
            ($i:expr) => { *nmap.get($i as usize).unwrap_or_else(|| bad!("name index {} not defined", $i)) };
        }
        macro_rules! gl {
            ($i:expr) => { *lmap.get($i as usize).unwrap_or_else(|| bad!("level index {} not defined", $i)) };
        }
        macro_rules! ge {
            ($i:expr) => {{
                if $i >= local_exprs { bad!("expr index {} not defined", $i) }
                ebase + $i
            }};
        }
        macro_rules! lit {
            ($tag:expr, $raw:expr) => {{
                let mut key: Vec<u8> = vec![$tag];
                key.extend_from_slice($raw);
                match lit_ix.get(&key) {
                    Some(o) => *o,
                    None => {
                        let o = put_blob!($raw);
                        lit_ix.insert(key, o);
                        o
                    }
                }
            }};
        }
        loop {
            buf.clear();
            let n = reader.read_until(b'\n', &mut buf)?;
            if n == 0 {
                break;
            }
            bytes_in += n as u64;
            while buf.last() == Some(&b'\n') || buf.last() == Some(&b'\r') {
                buf.pop();
            }
            if buf.is_empty() {
                continue;
            }
            lines += 1;
            fline += 1;
            if let Some((f, arg, ie)) = fast_app(&buf) {
                if ie != local_exprs {
                    bad!("expr index {}, expected {}", ie, local_exprs);
                }
                exprs.u32s(&[T_APP, ge!(f), ge!(arg), 0])?;
                local_exprs += 1;
                n_exprs += 1;
                continue;
            }
            let l: Line = match serde_json::from_slice(&buf) {
                Ok(l) => l,
                Err(e) => bad!("{}", e),
            };
            if l.name_str.is_some() || l.num.is_some() {
                if l.i_n != Some(nmap.len() as u32) {
                    bad!("name index out of sequence");
                }
                let (pre, key, rec): (u32, Vec<u8>, Option<u64>) = match (&l.name_str, &l.num) {
                    (Some(s), _) => (gn!(s.pre), s.str.get().as_bytes().to_vec(), None),
                    (_, Some(x)) => (gn!(x.pre), x.i.to_string().into_bytes(), Some(x.i)),
                    _ => unreachable!(),
                };
                let g = match name_ix.get(&(pre, key.clone())) {
                    Some(g) => *g,
                    None => {
                        match rec {
                            None => {
                                let off = put_blob!(&key);
                                names.u32s(&[1, pre, off as u32, (off >> 32) as u32])?;
                            }
                            Some(i) => names.u32s(&[2, pre, i as u32, (i >> 32) as u32])?,
                        }
                        name_ix.insert((pre, key), n_names);
                        n_names += 1;
                        n_names - 1
                    }
                };
                nmap.push(g);
            } else if l.succ.is_some() || l.max.is_some() || l.imax.is_some() || l.param.is_some() {
                if l.il != Some(lmap.len() as u32) {
                    bad!("level index out of sequence");
                }
                let key: [u32; 3] = if let Some(a) = l.succ {
                    [1, gl!(a), 0]
                } else if let Some([a, b]) = l.max {
                    [2, gl!(a), gl!(b)]
                } else if let Some([a, b]) = l.imax {
                    [3, gl!(a), gl!(b)]
                } else {
                    [4, gn!(l.param.unwrap()), 0]
                };
                let g = match level_ix.get(&key) {
                    Some(g) => *g,
                    None => {
                        levels.u32s(&key)?;
                        if key[0] == 4 {
                            paramlevels.push((key[1], n_levels));
                        }
                        level_ix.insert(key, n_levels);
                        n_levels += 1;
                        n_levels - 1
                    }
                };
                lmap.push(g);
            } else if l.ie.is_some() {
                if l.ie != Some(local_exprs) {
                    bad!("expr index out of sequence");
                }
                let rec: [u32; 4] = if let Some(i) = l.bvar {
                    [T_BVAR, u32::try_from(i).expect("bvar index over u32"), 0, 0]
                } else if let Some(lv) = l.sort {
                    [T_SORT, gl!(lv), 0, 0]
                } else if let Some(c) = l.cnst {
                    let us: Vec<u32> = c.us.iter().map(|x| gl!(*x)).collect();
                    let off = match us_map.get(&us) {
                        Some(o) => *o,
                        None => {
                            let o = us_off;
                            uslists.u32s(&[us.len() as u32])?;
                            uslists.u32s(&us)?;
                            us_off += 1 + us.len() as u32;
                            us_map.insert(us, o);
                            o
                        }
                    };
                    [T_CONST, gn!(c.name), off, 0]
                } else if let Some(a) = l.app {
                    [T_APP, ge!(a.f), ge!(a.arg), 0]
                } else if let Some(b) = l.lam.as_ref().or(l.forall_e.as_ref()) {
                    let bi = BINDER_INFO.iter().position(|x| *x == b.bi).unwrap_or_else(|| bad!("binderInfo {:?}", b.bi)) as u32;
                    let tag = if l.lam.is_some() { T_LAM } else { T_FORALL };
                    [tag | (bi << 4), gn!(b.name), ge!(b.ty), ge!(b.body)]
                } else if let Some(x) = l.let_e {
                    let name = gn!(x.name);
                    if name >= (1 << 27) {
                        bad!("more than 2^27 names");
                    }
                    [T_LET | ((x.nondep as u32) << 4) | (name << 5), ge!(x.ty), ge!(x.value), ge!(x.body)]
                } else if let Some(p) = l.proj {
                    [T_PROJ, gn!(p.type_name), p.idx, ge!(p.st)]
                } else if let Some(v) = l.nat_val {
                    let off = lit!(b'n', v.get().as_bytes());
                    [T_NAT, off as u32, (off >> 32) as u32, 0]
                } else if let Some(v) = l.str_val {
                    let off = lit!(b's', v.get().as_bytes());
                    [T_STR, off as u32, (off >> 32) as u32, 0]
                } else if let Some(m) = l.mdata {
                    let off = lit!(b'm', m.data.get().as_bytes());
                    [T_MDATA, ge!(m.expr), off as u32, (off >> 32) as u32]
                } else {
                    bad!("unknown expression shape");
                };
                exprs.u32s(&rec)?;
                local_exprs += 1;
                n_exprs += 1;
            } else if let Some((kind, key, body)) = [
                (K_AXIOM, "axiom", l.axiom),
                (K_DEF, "def", l.def),
                (K_THM, "thm", l.thm),
                (K_OPAQUE, "opaque", l.opaque),
                (K_QUOT, "quot", l.quot),
                (K_IND, "inductive", l.inductive),
            ]
            .into_iter()
            .find_map(|(k, key, b)| b.map(|b| (k, key, b)))
            {
                let mut v: Value = serde_json::from_str(body.get()).unwrap_or_else(|e| bad!("{}", e));
                // rewrite the line's indices from this file's numbering to the shared one
                let mut oops: Option<u32> = None;
                walk_decl(key, &mut v, false, &mut |x, k| {
                    let i = x.as_u64().unwrap_or(u64::MAX) as u32;
                    let g = match k {
                        Field::Name | Field::LevelParam => nmap.get(i as usize).copied(),
                        Field::Expr => if i < local_exprs { Some(ebase + i) } else { None },
                    };
                    match g {
                        Some(g) => *x = json!(g),
                        None => oops = Some(i),
                    }
                });
                if let Some(i) = oops {
                    bad!("declaration uses undefined index {}", i);
                }
                let mut mine: Vec<(u32, u32)> = Vec::new();
                if kind == K_IND {
                    for (role, k) in [(1u32, "types"), (2, "ctors"), (3, "recs")] {
                        for x in v[k].as_array().map(|a| a.as_slice()).unwrap_or(&[]) {
                            mine.push((x["name"].as_u64().unwrap() as u32, role));
                        }
                    }
                } else {
                    mine.push((v["name"].as_u64().unwrap() as u32, 0));
                }
                if mine.iter().any(|(n, _)| declared.contains(n)) {
                    dup_decls += 1; // Lean lets two modules prove the same generated theorem; the first one stands
                    continue;
                }
                for (n, role) in &mine {
                    declared.insert(*n);
                    declnames.push((*n, n_decls, *role));
                }
                if kind == K_QUOT {
                    quot_decls.push(n_decls);
                }
                kind_counts[kind as usize] += 1;
                let mut o = serde_json::Map::new();
                o.insert(key.to_string(), v);
                let off = put_blob!(&serde_json::to_vec(&Value::Object(o))?);
                decls.u32s(&[off as u32, (off >> 32) as u32, n_exprs, kind])?;
                n_decls += 1;
            } else if let Some(m) = l.meta {
                let this = format!("{{\"meta\":{}}}", m.get());
                match &meta {
                    None => meta = Some(this),
                    Some(first) if *first != this => bad!("this file's meta line differs from the first file's"),
                    _ => {}
                }
            } else {
                bad!("unrecognised line");
            }
        }
        drop(reader);
        module_decls.push([decl_lo, n_decls]);
        if delete_inputs {
            std::fs::remove_file(file)?; // the tables now hold it; a big library's exports and tables need not both fit on disk
        }
    }
    io_out.flush_all()?;
    let mut special: HashMap<String, u32> = HashMap::new();
    for t in SPECIAL_TOP {
        if let Some(g) = name_ix.get(&(0, format!("\"{}\"", t).into_bytes())) {
            special.insert(t.to_string(), *g);
        }
    }
    for (a, b) in SPECIAL_SUB {
        if let Some(g) = special.get(a).and_then(|pre| name_ix.get(&(*pre, format!("\"{}\"", b).into_bytes()))) {
            special.insert(format!("{}.{}", a, b), *g);
        }
    }
    let mut extra = serde_json::Map::new();
    extra.insert("modular".into(), json!(true));
    extra.insert("modules".into(), json!(files.len()));
    extra.insert("duplicate_declarations_dropped".into(), json!(dup_decls));
    extra.insert("module_decls".into(), json!(module_decls));
    finish_ingest_tables(
        work,
        declnames,
        paramlevels,
        false,
        extra,
        meta,
        (lines, bytes_in, n_names, n_levels, n_exprs, n_decls, us_map.len()),
        &kind_counts,
        quot_decls,
        special,
    )
}

// ---------------------------------------------------------------- tables

struct Tables {
    exprs: Mmap,
    names: Mmap,
    levels: Mmap,
    blob: Mmap,
    us: Mmap,
    decls: Mmap,
    declnames: Mmap,
    paramlevels: Mmap,
    stats: Value,
}

fn rd(m: &Mmap, byte_off: usize) -> u32 {
    u32::from_le_bytes(m[byte_off..byte_off + 4].try_into().unwrap())
}

impl Tables {
    fn open(work: &Path) -> io::Result<Tables> {
        let m = |n: &str| -> io::Result<Mmap> { unsafe { Mmap::map(&File::open(work.join(n))?) } };
        let stats: Value = serde_json::from_str(&std::fs::read_to_string(work.join("stats.json"))?)?;
        Ok(Tables {
            exprs: m("exprs.bin")?,
            names: m("names.bin")?,
            levels: m("levels.bin")?,
            blob: m("blob.bin")?,
            us: m("uslists.bin")?,
            decls: m("decls.bin")?,
            declnames: m("declnames.bin")?,
            paramlevels: m("paramlevels.bin")?,
            stats,
        })
    }
    fn n_exprs(&self) -> u32 {
        (self.exprs.len() / 16) as u32
    }
    fn n_names(&self) -> u32 {
        (self.names.len() / 16) as u32
    }
    fn n_levels(&self) -> u32 {
        (self.levels.len() / 12) as u32
    }
    fn n_decls(&self) -> u32 {
        (self.decls.len() / 16) as u32
    }
    fn expr(&self, i: u32) -> [u32; 4] {
        let o = i as usize * 16;
        [rd(&self.exprs, o), rd(&self.exprs, o + 4), rd(&self.exprs, o + 8), rd(&self.exprs, o + 12)]
    }
    fn name(&self, i: u32) -> [u32; 4] {
        let o = i as usize * 16;
        [rd(&self.names, o), rd(&self.names, o + 4), rd(&self.names, o + 8), rd(&self.names, o + 12)]
    }
    fn level(&self, i: u32) -> [u32; 3] {
        let o = i as usize * 12;
        [rd(&self.levels, o), rd(&self.levels, o + 4), rd(&self.levels, o + 8)]
    }
    fn blob_at(&self, off: u64) -> &[u8] {
        let o = off as usize;
        let len = rd(&self.blob, o) as usize;
        &self.blob[o + 4..o + 4 + len]
    }
    fn us_len(&self, off: u32) -> u32 {
        rd(&self.us, off as usize * 4)
    }
    fn us_at(&self, off: u32, k: u32) -> u32 {
        rd(&self.us, (off + 1 + k) as usize * 4)
    }
    /// (blob offset, number of exprs emitted before this declaration's line, kind)
    fn decl(&self, id: u32) -> (u64, u32, u32) {
        let o = id as usize * 16;
        (rd(&self.decls, o) as u64 | ((rd(&self.decls, o + 4) as u64) << 32), rd(&self.decls, o + 8), rd(&self.decls, o + 12))
    }
    fn decl_of_name(&self, name: u32) -> Option<u32> {
        let n = self.declnames.len() / 12;
        let (mut lo, mut hi) = (0usize, n);
        while lo < hi {
            let mid = (lo + hi) / 2;
            let k = rd(&self.declnames, mid * 12);
            if k == name {
                return Some(rd(&self.declnames, mid * 12 + 4));
            } else if k < name {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        None
    }
    fn param_level(&self, name: u32) -> Option<u32> {
        let n = self.paramlevels.len() / 8;
        let (mut lo, mut hi) = (0usize, n);
        while lo < hi {
            let mid = (lo + hi) / 2;
            let k = rd(&self.paramlevels, mid * 8);
            if k == name {
                return Some(rd(&self.paramlevels, mid * 8 + 4));
            } else if k < name {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        None
    }
}

// ---------------------------------------------------------------- declaration fields

#[derive(Clone, Copy, PartialEq)]
enum Field {
    Name,
    LevelParam,
    Expr,
}

/// Visit every index a declaration line carries. `stub` limits a theorem or opaque to its statement.
fn walk_decl(key: &str, body: &mut Value, stub: bool, f: &mut dyn FnMut(&mut Value, Field)) {
    fn list(v: &mut Value, k: Field, f: &mut dyn FnMut(&mut Value, Field)) {
        if let Some(a) = v.as_array_mut() {
            for x in a {
                f(x, k);
            }
        }
    }
    fn head(v: &mut Value, f: &mut dyn FnMut(&mut Value, Field)) {
        f(&mut v["name"], Field::Name);
        list(&mut v["levelParams"], Field::LevelParam, f);
        f(&mut v["type"], Field::Expr);
    }
    match key {
        "axiom" | "quot" => head(body, f),
        "def" | "thm" | "opaque" => {
            head(body, f);
            if !stub {
                f(&mut body["value"], Field::Expr);
                list(&mut body["all"], Field::Name, f);
            }
        }
        "inductive" => {
            for t in body["types"].as_array_mut().unwrap() {
                head(t, f);
                list(&mut t["all"], Field::Name, f);
                list(&mut t["ctors"], Field::Name, f);
            }
            for c in body["ctors"].as_array_mut().unwrap() {
                head(c, f);
                f(&mut c["induct"], Field::Name);
            }
            for r in body["recs"].as_array_mut().unwrap() {
                head(r, f);
                list(&mut r["all"], Field::Name, f);
                for rule in r["rules"].as_array_mut().unwrap() {
                    f(&mut rule["ctor"], Field::Name);
                    f(&mut rule["rhs"], Field::Expr);
                }
            }
        }
        other => die(format!("unknown declaration kind {:?}", other)),
    }
}

fn decl_value(t: &Tables, id: u32) -> (String, Value) {
    let (off, _, _) = t.decl(id);
    let v: Value = serde_json::from_slice(t.blob_at(off)).unwrap_or_else(|e| die(format!("declaration {}: {}", id, e)));
    match v {
        Value::Object(m) if m.len() == 1 => {
            let (k, b) = m.into_iter().next().unwrap();
            (k, b)
        }
        _ => die(format!("declaration {}: expected one key", id)),
    }
}

// ---------------------------------------------------------------- marking

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Copy,
    Stub,
}

struct Bits(Vec<u64>);
impl Bits {
    fn new(n: u32) -> Bits {
        Bits(vec![0u64; (n as usize + 64) / 64])
    }
    #[inline]
    fn get(&self, i: u32) -> bool {
        self.0[(i >> 6) as usize] & (1u64 << (i & 63)) != 0
    }
    /// Sets the bit; returns whether it was already set.
    #[inline]
    fn set(&mut self, i: u32) -> bool {
        let w = &mut self.0[(i >> 6) as usize];
        let m = 1u64 << (i & 63);
        let was = *w & m != 0;
        *w |= m;
        was
    }
}

struct Rank {
    bits: Vec<u64>,
    pre: Vec<u32>,
    total: u32,
}
impl Rank {
    fn new(b: Bits) -> Rank {
        let mut pre = Vec::with_capacity(b.0.len());
        let mut acc = 0u32;
        for w in &b.0 {
            pre.push(acc);
            acc += w.count_ones();
        }
        Rank { bits: b.0, pre, total: acc }
    }
    /// How many marked items come before `i`.
    #[inline]
    fn rank(&self, i: u32) -> u32 {
        let w = (i >> 6) as usize;
        self.pre[w] + (self.bits[w] & ((1u64 << (i & 63)) - 1)).count_ones()
    }
    fn for_each(&self, mut f: impl FnMut(u32) -> io::Result<()>) -> io::Result<()> {
        for (wi, w) in self.bits.iter().enumerate() {
            let mut x = *w;
            while x != 0 {
                let b = x.trailing_zeros();
                f((wi as u32) * 64 + b)?;
                x &= x - 1;
            }
        }
        Ok(())
    }
}

struct Marker<'t> {
    t: &'t Tables,
    em: Bits,
    nm: Bits,
    lm: Bits,
    lo: u32,
    hi: u32,
    /// Declarations outside [lo, hi) that the chunk needs, with how they travel and how far they are.
    ext: HashMap<u32, (Mode, u32)>,
    queue: VecDeque<u32>,
    quot_decls: Vec<u32>,
    inline_depth: u32,
    depth: u32,
    has_nat: bool,
    has_str: bool,
    missing: HashSet<u32>,
    forward: HashSet<u32>,
    wf_proofs: u64,
    /// Theorems a hints pass said the kernel reached into (by name), and the ones found so far (by declaration).
    whole_names: HashSet<String>,
    whole_ids: HashSet<u32>,
    stack: Vec<u32>,
    lstack: Vec<u32>,
}

impl<'t> Marker<'t> {
    fn mark_name(&mut self, mut i: u32) {
        while i != 0 && !self.nm.set(i) {
            i = self.t.name(i)[1];
        }
    }
    fn mark_level(&mut self, i: u32) {
        self.lstack.push(i);
        while let Some(i) = self.lstack.pop() {
            if i == 0 || self.lm.set(i) {
                continue;
            }
            let [tag, a, b] = self.t.level(i);
            match tag {
                1 => self.lstack.push(a),
                2 | 3 => {
                    self.lstack.push(a);
                    self.lstack.push(b);
                }
                4 => self.mark_name(a),
                _ => die(format!("level {}: bad tag {}", i, tag)),
            }
        }
    }
    fn need_const(&mut self, name: u32) {
        let id = match self.t.decl_of_name(name) {
            Some(id) => id,
            None => {
                self.missing.insert(name);
                return;
            }
        };
        if (id >= self.lo && id < self.hi) || self.ext.contains_key(&id) {
            return;
        }
        if id >= self.hi {
            // Declared after this chunk's range: in the original order no declaration here could see it,
            // so it is never needed, and assuming it would be assuming something not yet established.
            self.forward.insert(name);
            return;
        }
        let kind = self.t.decl(id).2;
        if kind == K_QUOT {
            for q in self.quot_decls.clone() {
                if !(q >= self.lo && q < self.hi) && !self.ext.contains_key(&q) {
                    self.ext.insert(q, (Mode::Copy, self.depth + 1));
                    self.queue.push_back(q);
                }
            }
            return;
        }
        // Only theorems travel as bare statements. A kernel never needs a theorem's proof to use it, with one
        // exception: to compute with a function defined by well-founded recursion it unfolds the proofs
        // that the recursion terminates. So a theorem stating `Acc ..` or `WellFounded ..` goes whole, and
        // --inline-depth remains as the fallback for anything else. Definitions, opaques and types go whole.
        // A theorem named by a hints pass (or standing at the head of such a theorem's proof) also goes whole.
        let hinted = kind == K_THM && (self.whole_ids.contains(&id) || (!self.whole_names.is_empty() && self.whole_names.contains(&name_string(self.t, name))));
        if hinted {
            self.whole_ids.insert(id);
        }
        let mode = if kind == K_THM && self.depth + 1 > self.inline_depth && !hinted && !self.states_termination(id) { Mode::Stub } else { Mode::Copy };
        if kind == K_THM && mode == Mode::Copy && !hinted && self.depth + 1 > self.inline_depth {
            self.wf_proofs += 1;
        }
        self.ext.insert(id, (mode, self.depth + 1));
        self.queue.push_back(id);
    }
    /// Does this theorem's statement end in `Acc ..` or `WellFounded ..` (after its quantifiers)?
    fn states_termination(&self, id: u32) -> bool {
        let wanted: Vec<u32> = ["Acc", "WellFounded"].iter().filter_map(|k| self.t.stats["special"][*k].as_u64().map(|x| x as u32)).collect();
        if wanted.is_empty() {
            return false;
        }
        let (_, body) = decl_value(self.t, id);
        let mut i = match body["type"].as_u64() {
            Some(i) => i as u32,
            None => return false,
        };
        loop {
            let [w0, w1, _, w3] = self.t.expr(i);
            match w0 & 15 {
                T_FORALL | T_LET => i = w3,
                T_APP | T_MDATA => i = w1,
                T_CONST => return wanted.contains(&w1),
                _ => return false,
            }
        }
    }
    fn mark_expr(&mut self, root: u32) {
        if self.em.get(root) {
            return;
        }
        self.stack.push(root);
        while let Some(i) = self.stack.pop() {
            if self.em.set(i) {
                continue;
            }
            let [w0, w1, w2, w3] = self.t.expr(i);
            match w0 & 15 {
                T_BVAR => {}
                T_SORT => self.mark_level(w1),
                T_CONST => {
                    self.mark_name(w1);
                    for k in 0..self.t.us_len(w2) {
                        let l = self.t.us_at(w2, k);
                        self.mark_level(l);
                    }
                    self.need_const(w1);
                }
                T_APP => {
                    if !self.em.get(w2) {
                        self.stack.push(w2);
                    }
                    if !self.em.get(w1) {
                        self.stack.push(w1);
                    }
                }
                T_LAM | T_FORALL => {
                    self.mark_name(w1);
                    self.stack.push(w3);
                    self.stack.push(w2);
                }
                T_LET => {
                    self.mark_name(w0 >> 5);
                    self.stack.push(w3);
                    self.stack.push(w2);
                    self.stack.push(w1);
                }
                T_PROJ => {
                    self.mark_name(w1);
                    self.need_const(w1);
                    self.stack.push(w3);
                }
                T_NAT => self.has_nat = true,
                T_STR => self.has_str = true,
                T_MDATA => self.stack.push(w1),
                other => die(format!("expr {}: bad tag {}", i, other)),
            }
        }
    }
    /// When the kernel opens a hinted theorem's proof and that proof is, at its head, another theorem, it will
    /// open that one next. Follow the head now, so a chain of such theorems costs one round, not one each.
    fn follow_head(&mut self, value: u32) {
        let mut i = value;
        loop {
            let [w0, w1, _, w3] = self.t.expr(i);
            match w0 & 15 {
                T_LAM | T_LET => i = w3,
                T_APP | T_MDATA => i = w1,
                T_CONST => {
                    if let Some(d) = self.t.decl_of_name(w1) {
                        if self.t.decl(d).2 == K_THM {
                            self.whole_ids.insert(d);
                        }
                    }
                    return;
                }
                _ => return,
            }
        }
    }

    fn process_decl(&mut self, id: u32, mode: Mode) {
        let (key, mut body) = decl_value(self.t, id);
        if key == "thm" && mode == Mode::Copy && self.whole_ids.contains(&id) {
            if let Some(v) = body["value"].as_u64() {
                self.follow_head(v as u32);
            }
        }
        let mut fields: Vec<(u32, Field)> = Vec::new();
        walk_decl(&key, &mut body, mode == Mode::Stub, &mut |v, k| {
            fields.push((v.as_u64().unwrap_or_else(|| die(format!("declaration {}: non-integer index", id))) as u32, k));
        });
        for (x, k) in fields {
            match k {
                Field::Name => self.mark_name(x),
                Field::LevelParam => {
                    self.mark_name(x);
                    match self.t.param_level(x) {
                        Some(l) => self.mark_level(l),
                        None => die(format!("declaration {}: universe parameter (name {}) has no level line", id, x)),
                    }
                }
                Field::Expr => self.mark_expr(x),
            }
        }
    }
    fn drain(&mut self) {
        while let Some(id) = self.queue.pop_front() {
            let (mode, depth) = self.ext[&id];
            self.depth = depth;
            self.process_decl(id, mode);
        }
    }
    fn need_special(&mut self, keys: &[&str]) {
        for k in keys {
            if let Some(n) = self.t.stats["special"][*k].as_u64() {
                self.depth = 0;
                self.need_const(n as u32);
            }
        }
    }
}

// ---------------------------------------------------------------- emit

struct W {
    w: BufWriter<File>,
    ib: itoa::Buffer,
    bytes: u64,
    lines: u64,
}
impl W {
    fn s(&mut self, s: &[u8]) -> io::Result<()> {
        self.bytes += s.len() as u64;
        self.w.write_all(s)
    }
    fn n(&mut self, v: u64) -> io::Result<()> {
        let s = self.ib.format(v);
        self.bytes += s.len() as u64;
        self.w.write_all(s.as_bytes())
    }
    fn nl(&mut self) -> io::Result<()> {
        self.lines += 1;
        self.s(b"\n")
    }
}

fn emit(work: &Path, lo: u32, hi: u32, out: &Path, inline_depth: u32, whole: HashSet<String>) -> io::Result<()> {
    let t = Tables::open(work)?;
    if lo >= hi || hi > t.n_decls() {
        die(format!("bad range [{}, {}) of {} declarations", lo, hi, t.n_decls()));
    }
    let quot_decls: Vec<u32> = t.stats["quot_decls"].as_array().map(|a| a.iter().map(|x| x.as_u64().unwrap() as u32).collect()).unwrap_or_default();
    let mut m = Marker {
        t: &t,
        em: Bits::new(t.n_exprs()),
        nm: Bits::new(t.n_names()),
        lm: Bits::new(t.n_levels()),
        lo,
        hi,
        ext: HashMap::new(),
        queue: VecDeque::new(),
        quot_decls,
        inline_depth,
        depth: 0,
        has_nat: false,
        has_str: false,
        missing: HashSet::new(),
        forward: HashSet::new(),
        wf_proofs: 0,
        whole_names: HashSet::new(),
        whole_ids: HashSet::new(),
        stack: Vec::new(),
        lstack: Vec::new(),
    };
    m.whole_names = whole;
    for id in lo..hi {
        m.depth = 0;
        m.process_decl(id, Mode::Copy);
    }
    m.drain();
    // Literals need their types in the environment even if no expression names them.
    let (mut seeded_nat, mut seeded_str) = (false, false);
    loop {
        let mut again = false;
        if m.has_nat && !seeded_nat {
            m.need_special(&["Nat"]);
            seeded_nat = true;
            again = true;
        }
        if m.has_str && !seeded_str {
            m.need_special(&["String", "String.ofList", "String.mk", "Char", "Char.ofNat", "List", "Nat"]);
            seeded_str = true;
            again = true;
        }
        if !again {
            break;
        }
        m.drain();
    }
    let Marker { em, nm, lm, ext, missing, forward, has_nat, has_str, wf_proofs, whole_ids, .. } = m;
    let hinted_carried = ext.iter().filter(|(i, (md, _))| *md == Mode::Copy && whole_ids.contains(*i)).count();
    let (er, nr, lr) = (Rank::new(em), Rank::new(nm), Rank::new(lm));
    let rn = |i: u32| if i == 0 { 0 } else { nr.rank(i) as u64 + 1 };
    let rl = |i: u32| if i == 0 { 0 } else { lr.rank(i) as u64 + 1 };
    // Tables built from per-module exports may hold the same expression once per module. A kernel refuses a
    // file that defines an expression twice, so those are merged here: `canon` maps a marked node (by rank)
    // to its line number in this chunk.
    let modular = t.stats["modular"].as_bool().unwrap_or(false);
    let canon: std::cell::RefCell<Vec<u32>> = std::cell::RefCell::new(Vec::new());
    let mut seen: HashMap<[u32; 4], u32> = HashMap::new();
    let re = |i: u32| if modular { canon.borrow()[er.rank(i) as usize] as u64 } else { er.rank(i) as u64 };

    let mut w = W { w: BufWriter::with_capacity(1 << 24, File::create(out)?), ib: itoa::Buffer::new(), bytes: 0, lines: 0 };
    w.s(t.stats["meta"].as_str().unwrap().as_bytes())?;
    w.nl()?;
    nr.for_each(|i| {
        let [tag, pre, a, b] = t.name(i);
        w.s(b"{\"in\":")?;
        w.n(rn(i))?;
        if tag == 1 {
            w.s(b",\"str\":{\"pre\":")?;
            w.n(rn(pre))?;
            w.s(b",\"str\":")?;
            w.s(t.blob_at(a as u64 | ((b as u64) << 32)))?;
        } else {
            w.s(b",\"num\":{\"i\":")?;
            w.n(a as u64 | ((b as u64) << 32))?;
            w.s(b",\"pre\":")?;
            w.n(rn(pre))?;
        }
        w.s(b"}}")?;
        w.nl()
    })?;
    lr.for_each(|i| {
        let [tag, a, b] = t.level(i);
        w.s(b"{\"il\":")?;
        w.n(rl(i))?;
        match tag {
            1 => {
                w.s(b",\"succ\":")?;
                w.n(rl(a))?;
            }
            2 | 3 => {
                w.s(if tag == 2 { b",\"max\":[" as &[u8] } else { b",\"imax\":[" })?;
                w.n(rl(a))?;
                w.s(b",")?;
                w.n(rl(b))?;
                w.s(b"]")?;
            }
            _ => {
                w.s(b",\"param\":")?;
                w.n(rn(a))?;
            }
        }
        w.s(b"}")?;
        w.nl()
    })?;
    er.for_each(|i| {
        let [w0, w1, w2, w3] = t.expr(i);
        if modular {
            let c = |x: u32| re(x) as u32;
            let key = match w0 & 15 {
                T_APP => [w0, c(w1), c(w2), 0],
                T_LAM | T_FORALL => [w0, w1, c(w2), c(w3)],
                T_LET => [w0, c(w1), c(w2), c(w3)],
                T_PROJ => [w0, w1, w2, c(w3)],
                T_MDATA => [w0, c(w1), w2, w3],
                _ => [w0, w1, w2, w3],
            };
            let next = seen.len() as u32;
            let at = *seen.entry(key).or_insert(next);
            canon.borrow_mut().push(at);
            if at != next {
                return Ok(()); // already written under an earlier line
            }
        }
        let ie = re(i);
        match w0 & 15 {
            T_BVAR => {
                w.s(b"{\"bvar\":")?;
                w.n(w1 as u64)?;
                w.s(b",\"ie\":")?;
                w.n(ie)?;
                w.s(b"}")?;
            }
            T_SORT => {
                w.s(b"{\"ie\":")?;
                w.n(ie)?;
                w.s(b",\"sort\":")?;
                w.n(rl(w1))?;
                w.s(b"}")?;
            }
            T_CONST => {
                w.s(b"{\"const\":{\"name\":")?;
                w.n(rn(w1))?;
                w.s(b",\"us\":[")?;
                for k in 0..t.us_len(w2) {
                    if k > 0 {
                        w.s(b",")?;
                    }
                    w.n(rl(t.us_at(w2, k)))?;
                }
                w.s(b"]},\"ie\":")?;
                w.n(ie)?;
                w.s(b"}")?;
            }
            T_APP => {
                w.s(b"{\"app\":{\"arg\":")?;
                w.n(re(w2))?;
                w.s(b",\"fn\":")?;
                w.n(re(w1))?;
                w.s(b"},\"ie\":")?;
                w.n(ie)?;
                w.s(b"}")?;
            }
            T_LAM | T_FORALL => {
                let lam = w0 & 15 == T_LAM;
                if lam {
                    w.s(b"{\"ie\":")?;
                    w.n(ie)?;
                    w.s(b",\"lam\":{\"binderInfo\":\"")?;
                } else {
                    w.s(b"{\"forallE\":{\"binderInfo\":\"")?;
                }
                w.s(BINDER_INFO[((w0 >> 4) & 3) as usize].as_bytes())?;
                w.s(b"\",\"body\":")?;
                w.n(re(w3))?;
                w.s(b",\"name\":")?;
                w.n(rn(w1))?;
                w.s(b",\"type\":")?;
                w.n(re(w2))?;
                if lam {
                    w.s(b"}}")?;
                } else {
                    w.s(b"},\"ie\":")?;
                    w.n(ie)?;
                    w.s(b"}")?;
                }
            }
            T_LET => {
                w.s(b"{\"ie\":")?;
                w.n(ie)?;
                w.s(b",\"letE\":{\"body\":")?;
                w.n(re(w3))?;
                w.s(b",\"name\":")?;
                w.n(rn(w0 >> 5))?;
                w.s(if (w0 >> 4) & 1 == 1 { b",\"nondep\":true,\"type\":" as &[u8] } else { b",\"nondep\":false,\"type\":" })?;
                w.n(re(w1))?;
                w.s(b",\"value\":")?;
                w.n(re(w2))?;
                w.s(b"}}")?;
            }
            T_PROJ => {
                w.s(b"{\"ie\":")?;
                w.n(ie)?;
                w.s(b",\"proj\":{\"idx\":")?;
                w.n(w2 as u64)?;
                w.s(b",\"struct\":")?;
                w.n(re(w3))?;
                w.s(b",\"typeName\":")?;
                w.n(rn(w1))?;
                w.s(b"}}")?;
            }
            T_NAT | T_STR => {
                w.s(b"{\"ie\":")?;
                w.n(ie)?;
                w.s(if w0 & 15 == T_NAT { b",\"natVal\":" as &[u8] } else { b",\"strVal\":" })?;
                w.s(t.blob_at(w1 as u64 | ((w2 as u64) << 32)))?;
                w.s(b"}")?;
            }
            T_MDATA => {
                w.s(b"{\"ie\":")?;
                w.n(ie)?;
                w.s(b",\"mdata\":{\"data\":")?;
                w.s(t.blob_at(w2 as u64 | ((w3 as u64) << 32)))?;
                w.s(b",\"expr\":")?;
                w.n(re(w1))?;
                w.s(b"}}")?;
            }
            _ => unreachable!(),
        }
        w.nl()
    })?;

    // Declarations, in the order of the original export (which is dependency order).
    let mut ids: Vec<(u32, Mode)> = (lo..hi).map(|i| (i, Mode::Copy)).chain(ext.iter().map(|(i, (md, _))| (*i, *md))).collect();
    ids.sort_by_key(|x| x.0);
    let (mut n_stub, mut n_copy, mut n_inlined) = (0u64, 0u64, 0u64);
    for (id, mode) in &ids {
        let (key, mut body) = decl_value(&t, *id);
        let stub = *mode == Mode::Stub;
        walk_decl(&key, &mut body, stub, &mut |v, k| {
            let x = v.as_u64().unwrap() as u32;
            *v = json!(match k {
                Field::Name | Field::LevelParam => rn(x),
                Field::Expr => re(x),
            });
        });
        let line = if stub {
            n_stub += 1;
            json!({"axiom": {"name": body["name"], "levelParams": body["levelParams"], "type": body["type"], "isUnsafe": false}})
        } else {
            if !(*id >= lo && *id < hi) {
                n_copy += 1;
                if key == "thm" {
                    n_inlined += 1;
                }
            }
            let mut o = serde_json::Map::new();
            o.insert(key, body);
            Value::Object(o)
        };
        let s = serde_json::to_vec(&line)?;
        w.s(&s)?;
        w.nl()?;
    }
    w.w.flush()?;
    let node_lo = if lo == 0 { 0 } else { t.decl(lo - 1).1 };
    let node_hi = t.decl(hi - 1).1;
    println!(
        "{}",
        json!({
            "decl_lo": lo, "decl_hi": hi, "own_decl_lines": hi - lo, "own_nodes": node_hi - node_lo,
            "copied_decl_lines": n_copy, "stub_decl_lines": n_stub, "inlined_proofs": n_inlined,
            "exprs": if modular { seen.len() as u32 } else { er.total }, "merged_exprs": if modular { er.total - seen.len() as u32 } else { 0 },
            "names": nr.total, "levels": lr.total,
            "lines": w.lines, "bytes": w.bytes,
            "has_nat_lit": has_nat, "has_str_lit": has_str, "missing_constants": missing.len(), "forward_constants": forward.len(),
            "inline_depth": inline_depth, "termination_proofs_carried": wf_proofs, "hinted_proofs_carried": hinted_carried,
        })
    );
    Ok(())
}

// ---------------------------------------------------------------- show

fn name_string(t: &Tables, mut i: u32) -> String {
    let mut parts: Vec<String> = Vec::new();
    while i != 0 {
        let [tag, pre, a, b] = t.name(i);
        let off = a as u64 | ((b as u64) << 32);
        parts.push(if tag == 1 { serde_json::from_slice::<String>(t.blob_at(off)).unwrap_or_default() } else { off.to_string() });
        i = pre;
    }
    parts.reverse();
    parts.join(".")
}

/// What one declaration line is, by name, and which theorems and definitions it mentions directly.
/// A diagnostic: the checks never use it.
fn show(work: &Path, id: u32) -> io::Result<()> {
    let t = Tables::open(work)?;
    let (key, body) = decl_value(&t, id);
    let names: Vec<String> = if key == "inductive" {
        body["types"].as_array().unwrap().iter().map(|x| name_string(&t, x["name"].as_u64().unwrap() as u32)).collect()
    } else {
        vec![name_string(&t, body["name"].as_u64().unwrap() as u32)]
    };
    let mut m = Marker {
        t: &t,
        em: Bits::new(t.n_exprs()),
        nm: Bits::new(t.n_names()),
        lm: Bits::new(t.n_levels()),
        lo: id,
        hi: id + 1,
        ext: HashMap::new(),
        queue: VecDeque::new(),
        quot_decls: Vec::new(),
        inline_depth: 0,
        depth: 0,
        has_nat: false,
        has_str: false,
        missing: HashSet::new(),
        forward: HashSet::new(),
        wf_proofs: 0,
        whole_names: HashSet::new(),
        whole_ids: HashSet::new(),
        stack: Vec::new(),
        lstack: Vec::new(),
    };
    m.process_decl(id, Mode::Copy);
    let mut direct: Vec<(u32, Mode)> = m.ext.iter().map(|(i, (md, _))| (*i, *md)).collect();
    direct.sort_by_key(|x| x.0);
    let label = |i: u32| {
        let (k, b) = decl_value(&t, i);
        if k == "inductive" { name_string(&t, b["types"][0]["name"].as_u64().unwrap() as u32) } else { name_string(&t, b["name"].as_u64().unwrap() as u32) }
    };
    let thms: Vec<String> = direct.iter().filter(|x| t.decl(x.0).2 == K_THM).map(|x| label(x.0)).collect();
    let others: Vec<String> = direct.iter().filter(|x| t.decl(x.0).2 != K_THM).map(|x| label(x.0)).collect();
    println!("{}", json!({"decl": id, "kind": key, "names": names, "own_exprs": m.em.0.iter().map(|w| w.count_ones() as u64).sum::<u64>(),
                           "theorems_used_directly": thms, "other_constants_used_directly": others}));
    Ok(())
}

// ---------------------------------------------------------------- plan

fn plan(work: &Path, target_nodes: u64, one_per_module_from: Option<usize>) -> io::Result<()> {
    let t = Tables::open(work)?;
    let n = t.n_decls();
    // Cut points that must be honoured: from the named module on, every module is a chunk of its own
    // (so what one file uses from another always crosses a chunk boundary).
    let forced: HashSet<u32> = match one_per_module_from {
        Some(k) => t.stats["module_decls"].as_array().map(|a| a.iter().skip(k).map(|x| x[0].as_u64().unwrap() as u32).collect()).unwrap_or_default(),
        None => HashSet::new(),
    };
    let mut chunks = Vec::new();
    let (mut start, mut start_nodes) = (0u32, 0u64);
    for id in 0..n {
        let end = t.decl(id).1 as u64;
        let next_end = if id + 1 < n { t.decl(id + 1).1 as u64 } else { u64::MAX };
        if id + 1 == n || next_end - start_nodes > target_nodes || forced.contains(&(id + 1)) {
            chunks.push(json!({"chunk": chunks.len(), "lo": start, "hi": id + 1, "own_nodes": end - start_nodes}));
            start = id + 1;
            start_nodes = end;
        }
    }
    println!("{}", json!({"decl_lines": n, "exprs": t.n_exprs(), "target_nodes": target_nodes, "chunks": chunks}));
    Ok(())
}

// ---------------------------------------------------------------- main

fn flag(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1).cloned())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = "usage: splitter ingest <export|-> <workdir> | ingest-modules <list of per-module exports> <workdir> [--delete-inputs] | plan <workdir> --target-nodes N | emit <workdir> --lo A --hi B --out FILE [--inline-depth D] [--whole NAMES_FILE]";
    let r = match args.first().map(|s| s.as_str()) {
        Some("ingest") if args.len() >= 3 => ingest(&args[1], Path::new(&args[2])),
        Some("ingest-modules") if args.len() >= 3 => ingest_modules(&args[1], Path::new(&args[2]), args.iter().any(|a| a == "--delete-inputs")),
        Some("plan") if args.len() >= 2 => {
            let n = flag(&args, "--target-nodes").and_then(|s| s.parse().ok()).unwrap_or(20_000_000u64);
            plan(Path::new(&args[1]), n, flag(&args, "--one-per-module-from").and_then(|s| s.parse().ok()))
        }
        Some("show") if args.len() >= 2 => {
            let id: u32 = flag(&args, "--decl").and_then(|s| s.parse().ok()).unwrap_or_else(|| die("missing --decl".into()));
            show(Path::new(&args[1]), id)
        }
        Some("emit") if args.len() >= 2 => {
            let g = |n: &str| flag(&args, n).unwrap_or_else(|| die(format!("missing {}\n{}", n, usage)));
            let lo: u32 = g("--lo").parse().unwrap_or_else(|_| die("bad --lo".into()));
            let hi: u32 = g("--hi").parse().unwrap_or_else(|_| die("bad --hi".into()));
            let depth: u32 = flag(&args, "--inline-depth").and_then(|s| s.parse().ok()).unwrap_or(0);
            let whole: HashSet<String> = match flag(&args, "--whole") {
                Some(f) => std::fs::read_to_string(&f).unwrap_or_else(|e| die(format!("{}: {}", f, e))).lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect(),
                None => HashSet::new(),
            };
            emit(Path::new(&args[1]), lo, hi, Path::new(&g("--out")), depth, whole)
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

    fn sample_coc_ndjson() -> String {
        [
            r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"lean":{"version":"4.34.0-rc2","githash":"0"},"format":{"version":"3.1.0"}}}"#,
            r#"{"in":1,"str":{"pre":0,"str":"Lib"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"x"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"id_def"}}"#,
            r#"{"in":4,"str":{"pre":1,"str":"id_thm"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"bvar":0}"#,
            r#"{"ie":2,"bvar":1}"#,
            r#"{"ie":3,"forallE":{"name":2,"type":1,"body":2,"binderInfo":"default"}}"#,
            r#"{"ie":4,"forallE":{"name":2,"type":0,"body":3,"binderInfo":"default"}}"#,
            r#"{"ie":5,"lam":{"name":2,"type":1,"body":1,"binderInfo":"default"}}"#,
            r#"{"ie":6,"lam":{"name":2,"type":0,"body":5,"binderInfo":"default"}}"#,
            r#"{"ie":7,"const":{"name":3,"us":[]}}"#,
            r#"{"def":{"name":3,"levelParams":[],"type":4,"value":6,"hints":"abbrev","safety":"safe","all":[3]}}"#,
            r#"{"thm":{"name":4,"levelParams":[],"type":4,"value":7,"all":[4]}}"#,
        ]
        .join("\n")
            + "\n"
    }

    #[test]
    fn test_fast_app_and_parse_uint() {
        assert_eq!(fast_app(br#"{"app":{"arg":12,"fn":7},"ie":42}"#), Some((7, 12, 42)));
        assert_eq!(fast_app(br#"{"app":{"arg":12,"fn":7},"ie":42} "#), None);
        assert_eq!(fast_app(br#"{"ie":42,"sort":0}"#), None);
        let mut p = 0;
        assert_eq!(parse_uint(b"98765abc", &mut p), Some(98765));
        assert_eq!(p, 5);
    }

    #[test]
    fn test_ingest_plan_emit_and_show_roundtrip() {
        let dir = std::env::temp_dir().join(format!("splitter-unit-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let src_path = dir.join("input.ndjson");
        std::fs::write(&src_path, sample_coc_ndjson()).unwrap();

        let tables = dir.join("tables");
        ingest(src_path.to_str().unwrap(), &tables).unwrap();
        let t = Tables::open(&tables).unwrap();
        assert_eq!(t.n_decls(), 2);

        plan(&tables, 1, None).unwrap();
        show(&tables, 1).unwrap();

        let c0 = dir.join("c0.ndjson");
        let c1 = dir.join("c1.ndjson");
        emit(&tables, 0, 1, &c0, 0, HashSet::new()).unwrap();
        emit(&tables, 1, 2, &c1, 0, HashSet::new()).unwrap();

        let c1_text = std::fs::read_to_string(&c1).unwrap();
        assert!(c1_text.contains(r#""def":"#), "chunk 1 must copy used def");
        assert!(c1_text.contains(r#""thm":"#), "chunk 1 must emit own theorem");

        let _ = std::fs::remove_dir_all(&dir);
    }
}

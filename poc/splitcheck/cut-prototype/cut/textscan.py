#!/usr/bin/env python3
"""Find cut candidates WITHOUT parsing (for a declaration too big for Lean's parser).  textscan.py <src.lean> [--min B] [--max B]
One streaming pass over the bytes (mmap, constant memory besides the bracket stack):
  * comments (`--`, nested `/- -/`), string and char literals are skipped;
  * command starts: a line that begins in column 0 with a command keyword (a guess, to be validated by parsing
    the skeleton, in which the big regions are already replaced by placeholders);
  * candidates: maximal balanced `( )`, `⟨ ⟩`, `[ ]`, `{ }` regions with min <= size <= max, and `by` blocks
    (a `by` at the end of a line + the following lines that are indented deeper than the line of the `by`).
Prints JSON: commands [[start, stop], ..] and for the largest command its candidates [[start, stop, kind], ..]."""
import json, mmap, re, sys
KEYS = rb"(?:theorem|lemma|def|instance|example|abbrev|structure|inductive|class|namespace|section|end|open|universe|variable|set_option|@\[|private|protected|noncomputable|unsafe|partial|/--|attribute|macro|syntax|notation|infix|elab|mutual|initialize|deriving|export|#|axiom|opaque|omit|include)"
PAIRS = {b"(": b")", "⟨".encode(): "⟩".encode(), b"[": b"]", b"{": b"}"}
def scan(m, mn, mx):
    n = len(m); i = 0; col0 = True
    sw = lambda x, i: m[i:i+len(x)] == x
    cmds, stack, cands, bylines = [], [], [], []
    wrap = False  # previous command line was `... in` : this line continues it
    line_start = 0
    while i < n:
        c = m[i:i+1]
        if col0 and c not in b" \t\n":
            mm = re.match(KEYS, m[i:i+40])
            if mm and not stack and not wrap: cmds.append(i)
            eol = m.find(b"\n", i); eol = n if eol < 0 else eol
            wrap = bool(mm) and m[max(i, eol - 3):eol].strip().endswith(b"in") and bytes(m[i:i+10]).startswith((b"set_option", b"open"))
        if c == b"\n": col0 = True; line_start = i + 1; i += 1; continue
        col0 = False
        if sw(b"--", i):
            j = m.find(b"\n", i); i = n if j < 0 else j; continue
        if sw(b"/-", i):
            d = 1; i += 2
            while i < n and d:
                if sw(b"/-", i): d += 1; i += 2
                elif sw(b"-/", i): d -= 1; i += 2
                else: i += 1
            continue
        if c == b'"':
            i += 1
            while i < n and m[i:i+1] != b'"': i += 2 if m[i:i+1] == b"\\" else 1
            i += 1; continue
        op = next((o for o in PAIRS if sw(o, i)), None)
        if op: stack.append((i, PAIRS[op], [])); i += len(op); continue
        if stack and sw(stack[-1][1], i):
            s, cl, kids = stack.pop(); e = i + len(cl); node = (s, e, kids)
            (stack[-1][2] if stack else cands).append(node); i = e; continue
        if sw(b"by\n", i) and m[i-1:i] in b" \t(": bylines.append((line_start, i))
        i += 1
    out = []
    def choose(nd):
        s, e, kids = nd
        if e - s <= mx:
            if e - s >= mn: out.append([s, e, "bracket"])
        else:
            for k in kids: choose(k)
    for nd in cands: choose(nd)
    for ls, b in bylines:  # indentation block after `by`
        ind = len(m[ls:b]) - len(m[ls:b].lstrip(b" ")); j = m.find(b"\n", b) + 1; e = j
        while e < n:
            eol = m.find(b"\n", e); eol = n if eol < 0 else eol
            line = m[e:eol]
            if line.strip() and len(line) - len(line.lstrip(b" ")) <= ind: break
            e = eol + 1
        if mn <= e - j: out.append([j, e, "by-block"])
    return cmds, out
def main():
    arg = lambda nm, d: int(sys.argv[sys.argv.index(nm) + 1]) if nm in sys.argv else d
    with open(sys.argv[1], "rb") as f:
        m = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
        cmds, cands = scan(m, arg("--min", 2000), arg("--max", 20000))
        bounds = cmds + [len(m)]
        rng = [[bounds[k], bounds[k+1]] for k in range(len(cmds))]
        big = max(rng, key=lambda r: r[1] - r[0])
        inside = [c for c in cands if big[0] <= c[0] and c[1] <= big[1]]
        print(json.dumps({"commands": rng if len(rng) < 50 else len(rng), "largest": big, "candidates": len(inside),
                          "candidate_bytes": sum(c[1] - c[0] for c in inside), "kinds": sorted({c[2] for c in inside}),
                          "first": inside[:3]}))
main()

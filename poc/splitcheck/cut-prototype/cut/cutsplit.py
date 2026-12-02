#!/usr/bin/env python3
"""Source-to-source rewriter that inserts cut markers (prototype; text level).

  cutsplit.py term   <src.lean> <workdir> <Mod> [--max BYTES] [--min BYTES]
  cutsplit.py tactic <src.lean> <workdir> <Mod> [--chunk LINES] [--bullet LINES]

Cuts the LARGEST command of the file.
  term:    every maximal `⟨ ... ⟩` region of at most --max bytes becomes `(cut% k)`; the region goes to a piece.
  tactic:  the declaration must end in `:= by` + an indented script. The script is replaced by `cut_rest 0`;
           the script is then cut into a chain of chunks of --chunk lines (each chunk ends in `cut_rest next`)
           and every bullet (`·`) whose body has at least --bullet lines is cut out as its own piece.
Writes <workdir>/<Mod>/{Skel,P<k>,Final}.lean and <workdir>/<Mod>/plan.json (files in dependency order).
Two layouts:
  default  every file is its own module; pieces `import` the file that recorded their goal.
  --snap   everything stays ONE module: a piece file is the text of the file up to the declaration, a `cut_load`
           of the .olean that holds its goal, and one `cut_piece` command. It is run with
           `lean --incr-load <snapshot taken just before the declaration>`, so it starts from the
           exact elaboration state (private names, open namespaces, local notation, options) without redoing it.
           The final file `cut_load`s the pieces' .olean files.
           (One snapshot only, taken just before the declaration: goals travel in the .olean files.)
Command boundaries come from Lean's own parser (tools/drive --ranges).
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
DRIVE = os.path.join(HERE, "..", "tools", ".lake", "build", "bin", "drive")
SCOPE = {"namespace", "section", "end", "open", "universe", "variable", "set_option", "noncomputableSection", "mutual"}
OPEN, CLOSE = "⟨".encode(), "⟩".encode()


def ranges(src):
    out = subprocess.run([DRIVE, src, "--ranges"], capture_output=True, text=True, check=True).stdout
    rows = [json.loads(l) for l in out.splitlines() if l.startswith("{")]
    return rows[0]["header_end"], [r for r in rows[1:] if not r["kind"].endswith(".eoi")]


def arg(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def main():
    mode, src, work, mod = sys.argv[1:5]
    b = open(src, "rb").read()
    header_end, cmds = ranges(src)
    big = max(range(len(cmds)), key=lambda i: cmds[i]["stop"] - cmds[i]["start"])
    d0, d1 = cmds[big]["start"], cmds[big]["stop"]
    header = b[:header_end].decode()
    prefix = b[header_end:d0].decode()
    decl = b[d0:d1]
    suffix = b[d1:].decode()
    scope = "".join(b[c["start"]:c["stop"]].decode() for c in cmds[:big] if c["kind"].split(".")[-1] in SCOPE)
    opts = re.match(r"(?:set_option\s+\S+\s+\S+\s+in\s+)*", decl.decode()).group(0)
    os.makedirs(os.path.join(work, mod), exist_ok=True)
    files, plan = {}, []  # name -> text ; (name, deps)
    snap = "--snap" in sys.argv
    pending = []

    def piece(k, body, dep, record):
        pending.append((f"P{k}", dep, f"{opts}{'cut_record in\n' if record else ''}cut_piece {k} {body}\n", record))
        plan.append((f"P{k}", [dep]))

    tcuts = []  # names of the pieces cut out of the statement
    if mode == "term":
        mx, mn = arg("--max", 20000), arg("--min", 200)
        # the proof starts at the first `:=` outside all brackets
        depth, i, bound = 0, 0, len(decl)
        while i < len(decl):
            c = decl[i:i+1]
            if c in b"([{" or decl.startswith(OPEN, i): depth += 1
            elif c in b")]}" or decl.startswith(CLOSE, i): depth -= 1
            elif depth == 0 and decl.startswith(b":=", i): bound = i; break
            i += 1
        def regions(lo, hi, op, cl):
            """maximal bracket pairs of at most --max bytes inside decl[lo:hi]"""
            stack, top, i = [], [], lo
            while True:
                j, j2 = decl.find(op, i, hi), decl.find(cl, i, hi)
                if j2 < 0: break
                if 0 <= j < j2:
                    stack.append([j, None, []]); i = j + len(op)
                else:
                    node = stack.pop(); node[1] = j2 + len(cl)
                    (stack[-1][2] if stack else top).append(node); i = j2 + len(cl)
            cuts = []
            def choose(n):
                if n[1] - n[0] <= mx:
                    if n[1] - n[0] >= mn: cuts.append((n[0], n[1]))
                else:
                    for c in n[2]: choose(c)
            for n in top: choose(n)
            return cuts
        stmt_cuts = regions(0, bound, b"(", b")") if "--stmt" in sys.argv else []
        if stmt_cuts and not snap: sys.exit("--stmt needs --snap")
        cuts = stmt_cuts + regions(bound, len(decl), OPEN, CLOSE)
        out, pos = [], 0
        for k, (s, e) in enumerate(cuts):
            out.append(decl[pos:s].decode()); out.append(f"(cut% {k})"); pos = e
            if k < len(stmt_cuts): tcuts.append(f"P{k}")
            piece(k, ":=\n  " + decl[s:e].decode(), "SkelA" if k < len(stmt_cuts) else "Skel", False)
        out.append(decl[pos:].decode())
        skel_decl = "".join(out)
    else:
        chunk, bullet = arg("--chunk", 200), arg("--bullet", 50)
        text = decl.decode()
        m = re.search(r":=\s*by[ \t]*\n", text)
        head, script = text[:m.end()], [l for l in text[m.end():].split("\n") if l.strip()]
        ind = lambda l: len(l) - len(l.lstrip(" "))
        base0 = ind(script[0])
        skel_decl = head + " " * base0 + "cut_rest 0\n"
        counter = [0]
        def emit(k, lines, dep):
            base = ind(lines[0])
            items = []
            for l in lines:
                if ind(l) == base: items.append([l])
                else: items[-1].append(l)
            new, children, cnt = [], [], 0
            for idx, it in enumerate(items):
                if cnt >= chunk:
                    counter[0] += 1; k2 = counter[0]
                    new.append(" " * base + f"cut_rest {k2}")
                    children.append((k2, [l for x in items[idx:] for l in x]))
                    break
                first = it[0].lstrip(" ")
                if first.startswith("·") and len(it) >= bullet:
                    counter[0] += 1; k3 = counter[0]
                    rest = first[1:].lstrip(" ")
                    body = ([" " * (base + 2) + rest] if rest else []) + it[1:]
                    new.append(" " * base + f"· cut_rest {k3}")
                    children.append((k3, body))
                else:
                    new.extend(it)
                cnt += len(it)
            piece(k, "=>\n" + "\n".join(new), dep, bool(children))
            for kc, ls in children: emit(kc, ls, f"P{k}")
        emit(0, script, "Skel")

    files["Skel"] = f"{header}import CutTool\n{prefix}cut_record in\n{skel_decl}"
    if not files["Skel"].endswith("\n"): files["Skel"] += "\n"
    plan.insert(0, ("Skel", []))
    pieces = [n for n, _ in plan if n != "Skel"]
    olean = lambda n: os.path.join(os.path.abspath(work), "build", mod, n + ".olean")
    if snap:
        # one snapshot, taken just before the declaration; every later file starts from it
        files["Prefix"] = f"{header}import CutTool\n{prefix}"
        for name, dep, cmd, record in pending:
            files[name] = files["Prefix"] + f'cut_load "{olean(dep)}" {name[1:]}\n' + cmd
        loads = "".join(f'cut_load "{olean(p)}"\n' for p in pieces)
        files["Final"] = f"{files['Prefix']}{loads}{'cut_link' + chr(10) if mode == 'tactic' else ''}{skel_decl}{suffix}"
        rec = f"cut_record in\n{skel_decl}" + ("" if skel_decl.endswith("\n") else "\n")
        files["Skel"] = files["Prefix"] + "".join(f'cut_load "{olean(p)}"\n' for p in tcuts) + rec
        order = ["Prefix"]
        if tcuts:  # statement pieces first; the skeleton is then recorded again with the statement spliced in
            files["SkelA"] = files["Prefix"] + rec
            order += ["SkelA"] + tcuts
        order += ["Skel"] + [p for p in pieces if p not in tcuts] + ["Final"]
        plan = [{"name": n, "load": None if n == "Prefix" else "Prefix", "save": n == "Prefix"} for n in order]
    else:
        for name, dep, cmd, record in pending:
            files[name] = f"import {mod}.{dep}\n{scope}{cmd}"
        files["Final"] = header + "".join(f"import {mod}.{p}\n" for p in pieces) + scope + "cut_link\n" + skel_decl + suffix
        plan.append(("Final", pieces))
    for name, textf in files.items():
        open(os.path.join(work, mod, name + ".lean"), "w").write(textf)
    json.dump({"mod": mod, "plan": plan}, open(os.path.join(work, mod, "plan.json"), "w"))
    sizes = sorted(len(files[p]) for p in pieces)
    print(f"{mod}: {len(pieces)} pieces, piece bytes min/median/max = {sizes[0]}/{sizes[len(sizes)//2]}/{sizes[-1]}, skeleton {len(files['Skel'])} bytes (original {len(b)})")


main()

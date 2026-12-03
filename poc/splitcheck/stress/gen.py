#!/usr/bin/env python3
"""Generate a good Lean library that is big in exactly one way.

    gen.py <shape> <size> <outdir>       writes a Lake project (core Lean only) and prints what it made

Declarations that are large on purpose lift Lean's per-declaration elaboration limit (`maxHeartbeats`), as real
libraries with large declarations do. Every library here is correct, uses plain Lean source (no metaprogramming, no `sorry`, no extra axioms) and
imports only `Init`. The point is the shape: each generator grows along one axis, so a pipeline that claims to
take "any good library of any size" can be tried on each axis separately and at growing sizes. The output is
a function of (shape, size) alone: same arguments, same bytes.

    width      `size` independent small theorems, 1,000 to a file
    chain      `size` theorems, each using the one before; files import each other in a chain
    bigproof   one theorem whose proof is a balanced tree with `size` distinct leaves
    deep       one definition nested `size` levels deep (a list literal) and a theorem that walks it
    compute    one theorem the kernel can only settle by computing: about 2^size steps and 2^size memory
    spin       one theorem the kernel can only settle by computing `size` steps, in little memory
    fanin      one theorem that uses `size` other theorems directly
    defcone    a tower of `size` definitions that the kernel must open one after another
    unfold     a theorem whose check makes the kernel open a chain of `size` other theorems' proofs
    wfcompute  a function defined by well-founded recursion, evaluated by the kernel on 2^size
    natlit     a number literal of `size` digits that the kernel computes with
    modules    `size` one-theorem modules in an import chain
    bigfile    `size` small theorems in one file
    inductives `size` small inductive types, each with a theorem by cases
    haves      one theorem proved by a flat tactic script of `size` steps, each using the one before
"""
import hashlib
import json
import os
import sys

TOOLCHAIN = "leanprover/lean4:v4.34.0-rc2"
PER_FILE = 1000


def balanced(leaves, lo, hi, join):
    """A balanced binary tree over leaves[lo:hi], as text."""
    if hi - lo == 1:
        return leaves(lo)
    mid = (lo + hi) // 2
    return join(balanced(leaves, lo, mid, join), balanced(leaves, mid, hi, join))


def files_width(n):
    out, imports = {}, []
    for f in range(0, n, PER_FILE):
        name = f"W{f // PER_FILE}"
        body = "".join(f"theorem w{i} : ({i} : Nat) + {i + 1} = {2 * i + 1} := rfl\n" for i in range(f, min(n, f + PER_FILE)))
        out[name] = "namespace Stress\n" + body + "end Stress\n"
        imports.append(name)
    return out, imports, [f"Stress.w{n - 1}"]


def files_chain(n):
    out, imports = {}, []
    for f in range(0, n, PER_FILE):
        k = f // PER_FILE
        name = f"C{k}"
        head = f"import Stress.C{k - 1}\n" if k else ""
        body = "theorem c0 : (0 : Nat) ≤ 0 := Nat.le_refl 0\n" if k == 0 else ""
        body += "".join(f"theorem c{i} : (0 : Nat) ≤ {i} := Nat.le_succ_of_le c{i - 1}\n" for i in range(max(1, f), min(n, f + PER_FILE)))
        out[name] = head + "namespace Stress\n" + body + "end Stress\n"
        imports = [name]  # the last file imports all the others
    return out, imports, [f"Stress.c{n - 1}"]


def files_bigproof(n):
    stmt = balanced(lambda i: f"({i} : Nat) = {i}", 0, n, lambda a, b: f"({a} ∧ {b})")
    proof = balanced(lambda i: "rfl", 0, n, lambda a, b: f"⟨{a}, {b}⟩")
    src = f"namespace Stress\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem bigproof : {stmt} :=\n  {proof}\nend Stress\n"
    return {"Big": src}, ["Big"], ["Stress.bigproof"]


def files_deep(n):
    xs = ", ".join(str(i % 7) for i in range(n))
    src = f"namespace Stress\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\ndef xs : List Nat := [{xs}]\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\ntheorem deep : xs.length = {n} := by decide +kernel\nend Stress\n"
    return {"Deep": src}, ["Deep"], ["Stress.deep"]


UNARY = """inductive U where | z | s (u : U)
def U.add : U → U → U
  | a, .z => a
  | a, .s b => .s (U.add a b)
def U.pow2 : Nat → U
  | 0 => .s .z
  | n+1 => U.add (U.pow2 n) (U.pow2 n)
def U.even : U → Bool
  | .z => true
  | .s .z => false
  | .s (.s u) => U.even u
"""


def files_compute(k):
    src = "namespace Stress\n" + UNARY + f"set_option maxHeartbeats 0 in\ntheorem compute : U.even (U.pow2 {k}) = true := by decide +kernel\nend Stress\n"
    return {"Compute": src}, ["Compute"], ["Stress.compute"]


def files_spin(n):
    src = (
        # matching on the flag forces it at every step, so the term stays small while the step count grows
        "namespace Stress\ndef spin : Nat → Bool → Bool\n  | 0, b => b\n  | n+1, true => spin n false\n  | n+1, false => spin n true\n"
        f"set_option maxHeartbeats 0 in\ntheorem spun : spin {n} true = {'true' if n % 2 == 0 else 'false'} := by decide +kernel\nend Stress\n"
    )
    return {"Spin": src}, ["Spin"], ["Stress.spun"]


def files_sorrydep(n):
    """NOT a good library: a negative test of per-target axioms. `helper` is `sorry` in module A; module B proves
    `n` theorems from it and the target `Stress.target`, so the target reaches `sorryAx` only through another
    chunk (with one chunk per module). The join must refuse the target."""
    a = "namespace Stress\ntheorem helper : 2 + 2 = 4 := sorry\nend Stress\n"
    b = ("import Stress.A\nnamespace Stress\n" + "".join(f"theorem t{i} : 2 + 2 = 4 := helper\n" for i in range(n))
         + "theorem target : 4 = 2 + 2 := helper.symm\nend Stress\n")
    return {"A": a, "B": b}, ["B"], ["Stress.target"]

def files_axiomdep(n):
    """A good library, the positive twin of `sorrydep`: `helper` is proved with `propext` (a permitted axiom) in
    module A; module B proves `n` theorems and the target `Stress.target` from it, so the target reaches
    `propext` only through another chunk. The join must accept the target and list `propext` among its axioms."""
    a = ("namespace Stress\ntheorem helper (p q : Prop) (h : p ↔ q) : p = q := propext h\n"
         "theorem helper2 : (True ∧ True) = True := helper _ _ ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\nend Stress\n")
    b = ("import Stress.A\nnamespace Stress\n" + "".join(f"theorem t{i} : (True ∧ True) = True := helper2\n" for i in range(n))
         + "theorem target : True = (True ∧ True) := helper2.symm\nend Stress\n")
    return {"A": a, "B": b}, ["B"], ["Stress.target"]


STEPPED = "import Stepper\nset_option stepper.enable true\n"


def files_computestep(k):
    """`compute`, with its one long kernel computation cut into many small theorems by the untrusted stepper
    (`stepper/`, routed through `decide +kernel`); the statement is unchanged and every piece is checked."""
    files, roots, targets = files_compute(k)
    return {m: STEPPED + src for m, src in files.items()}, roots, targets


def files_spinstep(n):
    """`spin`, cut into many small theorems by the stepper (see `files_computestep`)."""
    files, roots, targets = files_spin(n)
    return {m: STEPPED + src for m, src in files.items()}, roots, targets


def files_fanin(n):
    out, imports, _ = files_width(n)
    stmt = balanced(lambda i: f"(({i} : Nat) + {i + 1} = {2 * i + 1})", 0, n, lambda a, b: f"({a} ∧ {b})")
    proof = balanced(lambda i: f"w{i}", 0, n, lambda a, b: f"⟨{a}, {b}⟩")
    head = "".join(f"import Stress.{m}\n" for m in imports)
    out["Fanin"] = head + f"namespace Stress\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem fanin : {stmt} :=\n  {proof}\nend Stress\n"
    return out, ["Fanin"], ["Stress.fanin"]


def files_defcone(n):
    out = {}
    for f in range(0, n + 1, PER_FILE):
        k = f // PER_FILE
        head = f"import Stress.D{k - 1}\n" if k else ""
        body = "def d0 : Nat := 0\n" if k == 0 else ""
        body += "".join(f"def d{i} : Nat := d{i - 1} + 1\n" for i in range(max(1, f), min(n + 1, f + PER_FILE)))
        out[f"D{k}"] = head + "namespace Stress\n" + body + "end Stress\n"
    last = f"D{n // PER_FILE}"
    out["DefCone"] = f"import Stress.{last}\nnamespace Stress\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\ntheorem defcone : d{n} = {n} := by decide +kernel\nend Stress\n"
    return out, ["DefCone"], ["Stress.defcone"]


def files_unfold(k):
    a = "namespace Stress\ntheorem h0 : True ∧ True := ⟨trivial, trivial⟩\n" + "".join(f"theorem h{i} : True ∧ True := h{i - 1}\n" for i in range(1, k + 1)) + "end Stress\n"
    b = (
        "import Stress.Proofs\nnamespace Stress\n"
        "def pick (h : True ∧ True) : Nat := And.casesOn (motive := fun _ => Nat) h (fun _ _ => 5)\n"
        f"theorem unfold : pick h{k} = 5 := by decide +kernel\nend Stress\n"
    )
    return {"Proofs": a, "Unfold": b}, ["Unfold"], ["Stress.unfold"]


def files_wfcompute(k):
    src = (
        "namespace Stress\ndef slowLog (n : Nat) : Nat := if h : n ≤ 1 then 0 else 1 + slowLog (n / 2)\ntermination_by n\ndecreasing_by omega\n"
        f"theorem wfcompute : slowLog {2 ** k} = {k} := by decide +kernel\nend Stress\n"
    )
    return {"Wf": src}, ["Wf"], ["Stress.wfcompute"]


def files_natlit(n):
    digits = "".join(str(1 + (i * 7) % 9) for i in range(n))
    src = f"namespace Stress\ndef lit : Nat := {digits}\ntheorem natlit : lit % 9 = {sum(int(c) for c in digits) % 9} := by decide +kernel\nend Stress\n"
    return {"Lit": src}, ["Lit"], ["Stress.natlit"]


def files_modules(n):
    out = {}
    for i in range(n):
        head = f"import Stress.M{i - 1}\n" if i else ""
        prev = f"Nat.le_succ_of_le m{i - 1}" if i else "Nat.le_refl 0"
        out[f"M{i}"] = head + f"namespace Stress\ntheorem m{i} : (0 : Nat) ≤ {i} := {prev}\nend Stress\n"
    return out, [f"M{n - 1}"], [f"Stress.m{n - 1}"]


def files_bigfile(n):
    body = "".join(f"theorem b{i} : ({i} : Nat) + {i + 1} = {2 * i + 1} := rfl\n" for i in range(n))
    return {"BigFile": "namespace Stress\n" + body + "end Stress\n"}, ["BigFile"], [f"Stress.b{n - 1}"]


def files_haves(n):
    steps = "".join(f"  have h{i} : (0 : Nat) ≤ {i} := Nat.le_succ_of_le h{i - 1}\n" for i in range(1, n + 1))
    src = f"namespace Stress\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\ntheorem haves : (0 : Nat) ≤ {n} := by\n  have h0 : (0 : Nat) ≤ 0 := Nat.le_refl 0\n{steps}  exact h{n}\nend Stress\n"
    return {"Haves": src}, ["Haves"], ["Stress.haves"]


def files_inductives(n):
    out, imports = {}, []
    for f in range(0, n, 200):
        name = f"I{f // 200}"
        body = "".join(
            f"inductive T{i} where | a | b | c (n : Nat)\ntheorem t{i} (x : T{i}) : x = .a ∨ x = .b ∨ ∃ n, x = .c n := by\n  cases x <;> simp\n" for i in range(f, min(n, f + 200))
        )
        out[name] = "namespace Stress\n" + body + "end Stress\n"
        imports.append(name)
    return out, imports, [f"Stress.t{n - 1}"]


SHAPES = {k[len("files_") :]: v for k, v in dict(globals()).items() if k.startswith("files_")}

# What each shape is for, said once here so the harness and the board read it instead of keeping lists of their
# own (a whole-grid rerun must judge every case by the same rule, with nothing decided by hand):
#   cut_at_files: shapes about one file using another; chunks are cut at file boundaries so uses cross chunks.
#   expect: the verdict the join must give. Most shapes are good libraries ("accepted"); a negative test names
#     the verdict "rejected" and text its reason must contain; a positive axiom test names the target's axioms.
CUT_AT_FILES = {"unfold", "chain", "defcone", "fanin", "modules", "sorrydep", "axiomdep"}
EXPECT = {
    "sorrydep": {"verdict": "rejected", "reason_has": "sorryAx"},
    "axiomdep": {"verdict": "accepted", "target_axioms": ["propext"]},
}


def main():
    if len(sys.argv) != 4 or sys.argv[1] not in SHAPES:
        sys.exit(__doc__)
    shape, size, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    files, roots, targets = SHAPES[shape](size)
    os.makedirs(os.path.join(out, "Stress"), exist_ok=True)
    tree = hashlib.sha256()
    written = {
        "lean-toolchain": TOOLCHAIN + "\n",
        # a [[require]] goes before [[lean_lib]]: the harness appends options (e.g. Lean's kernel off) to the end
        # of the file, and they must land in [[lean_lib]]
        "lakefile.toml": 'name = "stress"\ndefaultTargets = ["Stress"]\n'
        + (f'\n[[require]]\nname = "stepper"\npath = "{os.environ["STRESS_STEPPER"]}"\n' if shape.endswith("step") else "")
        + '\n[[lean_lib]]\nname = "Stress"\n',
        "Stress.lean": "".join(f"import Stress.{m}\n" for m in roots),
    }
    written.update({f"Stress/{name}.lean": src for name, src in files.items()})
    for path in sorted(written):
        with open(os.path.join(out, path), "w") as f:
            f.write(written[path])
        tree.update(path.encode() + b"\0" + written[path].encode() + b"\0")
    print(json.dumps({"shape": shape, "size": size, "modules": len(files), "source_bytes": sum(len(s) for s in written.values()), "targets": targets, "source_sha256": tree.hexdigest(), "toolchain": TOOLCHAIN,
                      "cut_at_files": shape in CUT_AT_FILES, "expect": EXPECT.get(shape, {"verdict": "accepted"})}))


if __name__ == "__main__":
    main()

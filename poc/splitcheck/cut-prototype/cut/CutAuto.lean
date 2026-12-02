/-
Driving the cut from OUTSIDE, on unmodified source.

This module is injected into a third-party file with `lean --setup setup.json` (the setup file may replace the
import list of the module, so the source is not edited). It registers elaborators for EXISTING syntax kinds; they
run before the built-in ones and fall through (`throwUnsupportedSyntax`) when they have nothing to do.

  -Dcut.auto=record   every anonymous constructor `⟨..⟩` whose source text is between cut.auto.min and
                      cut.auto.max bytes, whose expected type is a known proposition, is NOT elaborated: its goal
                      is recorded (`Cut.goal_<byte offset>_0`) and a piece file `P<offset>.lean` is written to
                      cut.auto.dir (= the file up to the declaration + `cut_load` + `cut_piece`). `Prefix.lean`
                      (the file up to the declaration) is written too, for `lean --incr-save`.
  -Dcut.auto=use      the same nodes elaborate to `Cut.aux_<offset>_0 ctx` if `P<offset>.olean` exists in
                      cut.auto.dir; a node whose piece is missing is simply elaborated as usual.
The cut id is the byte offset of the node, so no marker has to be inserted in the source.
-/
import CutTool
open Lean Meta Elab Term Command

namespace Cut

register_option cut.auto : String := { defValue := "off", descr := "off | record | use" }
register_option cut.auto.min : Nat := { defValue := 2000, descr := "smallest node (source bytes) that is cut" }
register_option cut.auto.max : Nat := { defValue := 20000, descr := "largest node (source bytes) that is cut" }
register_option cut.auto.dir : String := { defValue := ".", descr := "where pieces are written / read" }

/-- Remember where the command being elaborated starts (`cmdPos`: before any `set_option .. in` wrappers, which
are macros and already expanded here) and where the declaration itself starts. -/
@[command_elab Lean.Parser.Command.declaration] def noteDecl : CommandElab := fun stx => do
  if let (some p, some e) := (stx.getPos?, stx.getTailPos?) then
    cmdRange.set (some ((← read).cmdPos, p, e))
  throwUnsupportedSyntax

def sub (src : String) (b e : String.Pos.Raw) : String := (Substring.Raw.mk src b e).toString

@[term_elab Lean.Parser.Term.anonymousCtor] def autoCut : TermElab := fun stx expectedType? => do
  let opts ← getOptions
  let mode := cut.auto.get opts
  if mode == "off" then throwUnsupportedSyntax
  let some p := stx.getPos? (canonicalOnly := true) | throwUnsupportedSyntax
  let some e := stx.getTailPos? (canonicalOnly := true) | throwUnsupportedSyntax
  let size := e.byteIdx - p.byteIdx
  if size < cut.auto.min.get opts || size > cut.auto.max.get opts then throwUnsupportedSyntax
  let k := p.byteIdx
  let dir : System.FilePath := System.FilePath.mk (cut.auto.dir.get opts)
  tryPostponeIfNoneOrMVar expectedType?
  let some T := expectedType? | throwUnsupportedSyntax
  let T ← instantiateMVars T
  if T.hasExprMVar then
    tryPostpone
    throwUnsupportedSyntax  -- not cuttable here: elaborate as usual (its children may still be cut)
  unless (← isProp T) do throwUnsupportedSyntax
  if mode == "record" then
    let r ← try recordGoal k 0 T catch _ => throwUnsupportedSyntax
    unless (← getEnv).contains (countName k) do addNat (countName k) 1
    let src := (← getFileMap).source
    let some (s, d, _) ← cmdRange.get | throwError "cut.auto: no enclosing command"
    let pre := dir / "Prefix.lean"
    unless (← pre.pathExists) do IO.FS.writeFile pre (sub src 0 s)
    IO.FS.writeFile (dir / s!"P{k}.lean") <|
      sub src 0 s ++ s!"cut_load \"{dir / "Skel.olean"}\" {k}\n" ++ sub src s d ++ s!"cut_piece {k} :=\n  " ++ sub src p e ++ "\n"
    return r
  else
    if (← findPiece? k 0).isNone then
      let f := dir / s!"P{k}.olean"
      unless (← f.pathExists) do throwUnsupportedSyntax  -- no piece: elaborate as usual
      let (data, _) ← readModuleData f
      for ci in data.constants do
        if ci.name == auxName k 0 then
          if let .thmInfo v := ci then addDecl (.thmDecl { v with })
    useAux k 0 T

end Cut

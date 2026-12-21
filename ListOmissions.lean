import Lean.Replay
import Lean.CoreM

/-! Run from Lean/ after check.sh. 
List the unsafe or partial declarations excluded by the replay procedure. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  unless mods.length == 113 && mods.eraseDups.length == 113 do
    throw (IO.userError "Expected the 113 distinct project modules")
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  for m in mods do
    let (d, _) ← readModuleData (System.FilePath.mk (toString m ++ ".olean"))
    if d.isModule then throw (IO.userError "Expected a single legacy olean")
    for i in d.imports do
      unless mods.contains i.module || deps.any (·.module == i.module) do
        unless [`Lean, `Mathlib, `Init].any (fun n => n.isPrefixOf i.module) do
          throw (IO.userError s!"Unexpected external module {i.module}")
        deps := deps.push i
    for c in d.constants do
      if let .axiomInfo _ := c then
        throw (IO.userError s!"Project axiom {c.name}")
      if let some old := decls[c.name]? then
        unless old == c do throw (IO.userError s!"Duplicate constant {c.name}")
      else
        decls := decls.insert c.name c
        if c.isUnsafe || c.isPartial then skipped := skipped + 1
  IO.println s!"Read {mods.length} project modules, {decls.size} distinct declarations, no project axioms"
  IO.println s!"Kernel.replay omits {skipped} unsafe or partial declarations"
  for (n,c) in decls.toList do
    if c.isUnsafe || c.isPartial then IO.println s!"{n} unsafe={c.isUnsafe} partial={c.isPartial}"

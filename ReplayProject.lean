import Lean.Replay
import Lean.CoreM

/-! Run from Lean/ after check.sh. Load the dependency environment alone.
Replay the compiled project declarations into its kernel environment. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  unless mods.length == 125 && mods.eraseDups.length == 125 do
    throw (IO.userError "Expected the 125 distinct project modules")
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
  let base ← importModules deps {}
  for m in mods do
    if base.header.moduleNames.contains m then throw (IO.userError s!"Unexpected baseline import {m}")
  IO.println s!"Replaying against {deps.size} direct external imports"
  let result ← base.toKernelEnv.replay decls
  for name in [`Robin.Poly.all136, `Robin.Simplex.injective, `Robin.Simplex.rellich,
      `Robin.Simplex.system, `Robin.Line.polynomial_line, `Robin.Section.all_degrees,
      `Robin.Simplex.positive_triangles, `Robin.Simplex.trace_bound, `Robin.Sobolev.smooth_admits,
      `Robin.Sobolev.equiv, `Robin.Sobolev.trace_smooth, `Robin.Sobolev.weak_derivatives,
      `Robin.Sobolev.nonuniqueness, `Robin.Sobolev.exists_physical, `Robin.Cartesian.agreement,
      `Robin.Cartesian.localized_pair, `Robin.Cartesian.nonuniqueness,
      `Robin.Cartesian.sobolev_agreement, `Robin.WeakModes.weak_iff, `Robin.WeakModes.exists_modes,
      `Robin.WeakModes.uniform, `Robin.WeakModes.weak_pair,
      `Robin.Sobolev.Molli.gradient, `Robin.Sobolev.Molli.bound, `Robin.Sobolev.Molli.approx,
      `Robin.Sobolev.mem_iff_distributionalJet, `Robin.PDE.triangle_eq, `Robin.PDE.jet_iff,
      `Robin.PDE.represents_iff, `Robin.PDE.chart_iff, `Robin.PDE.transfer,
      `Robin.PDE.unique_derivatives, `Robin.PDE.physical_smooth, `Robin.PDE.smooth_dense,
      `Robin.PDE.smooth_derivatives, `Robin.PDE.edge_smooth, `Robin.PDE.solves_integral,
      `Robin.PDE.solves_smooth, `Robin.PDE.interior_equation, `Robin.PDE.eigen_eq,
      `Robin.PDE.weak_iff, `Robin.PDE.exists_modes, `Robin.PDE.value_dense,
      `Robin.PDE.Modes.basis_apply, `Robin.PDE.Modes.fourier, `Robin.PDE.localized_pair,
      `Robin.PDE.weak_pair] do
    unless decls.contains name && (result.find? name).isSome do
      throw (IO.userError s!"Missing {name}")
    IO.println s!"Replayed {name}"
  IO.println "Project replay succeeded"


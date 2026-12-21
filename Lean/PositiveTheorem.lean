import CenterProof
/-! Unconditional conclusion on a concrete variational domain. -/
namespace Robin.Simplex
open Robin.LocalPair
theorem positive_triangles :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let P := α⁻¹ • A x
      let R := α⁻¹ • B x
      Chart P ∧ Chart R ∧ P 2 = 0 ∧ 0 < R 2 ∧ DifferentShapes P R ∧
      R 0 * R 1 < P 0 * P 1 ∧
      (∀ i : Fin 3, robin α P i.val = robin α R i.val) ∧
      0.04828627 * α^2 < robin α R 3 - robin α P 3 :=
  fixed_positive Robin.Section.all_degrees
end Robin.Simplex
#check Robin.Simplex.positive_triangles
#print axioms Robin.Simplex.positive_triangles

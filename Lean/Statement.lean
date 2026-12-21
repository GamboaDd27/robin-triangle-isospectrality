import CenterBands
import LinePolynomial
import Endpoints
/-! A statement for independent inspection, with no free Hilbert-space inputs.
The two inequalities run over ALL polynomial degree spaces. -/
namespace Robin.Simplex
open Robin.LocalPair
noncomputable section

theorem layer_le_core (n : ℕ) : layer n ≤ core := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,_,rfl⟩
  exact Submodule.subset_span ⟨arr i j,rfl⟩

theorem byDegree (s : Bool) :
    CenterTest s ↔ ∀ n, ∀ f ∈ layer n, 161.001*centeredMass f ≤ energy (path s 0) f := by
  refine ⟨fun h n f hf => h f (layer_le_core n hf),?_⟩
  intro h f hf
  obtain ⟨n,hn⟩ := polynomial hf
  exact h n f hn

theorem fixed_positive
    (ineq : ∀ (s : Bool) (n : ℕ), ∀ f ∈ layer n,
      161.001 * centeredMass f ≤ energy (path s 0) f) :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let P := α⁻¹ • A x
      let R := α⁻¹ • B x
      Chart P ∧ Chart R ∧ P 2 = 0 ∧ 0 < R 2 ∧ DifferentShapes P R ∧
      R 0 * R 1 < P 0 * P 1 ∧
      (∀ i : Fin 3, robin α P i.val = robin α R i.val) ∧
      0.04828627 * α^2 < robin α R 3 - robin α P 3 :=
  positive ((byDegree false).mpr (ineq false)) ((byDegree true).mpr (ineq true))

end
end Robin.Simplex
#check Robin.Simplex.fixed_positive
#print axioms Robin.Simplex.fixed_positive

import CartesianEquality
/-!
# Nonuniqueness for the first three Robin eigenvalues of triangles

The vertices are (0,0), (p 0,0), (p 2,p 1). The definition of
Cartesian.eigenvalue in CartesianCore uses smooth trial functions
on the plane, actual Cartesian integrals and no spectral inputs.
All three boundary edges have the same coefficient α.
-/
namespace Robin.Cartesian
open Robin.Sobolev Robin.Simplex Robin.Section Robin.Tri Robin.LocalPair Robin.DenseFrames
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 5000000


theorem localized_pair :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let p := α⁻¹ • A x
      let q := α⁻¹ • B x
      Chart p ∧ Chart q ∧ scalene p ∧ scalene q ∧
      rightAngled p ∧ acute q ∧ ¬similar p q ∧ Sobolev.area q < Sobolev.area p ∧
      (∀ i : Fin 3, eigenvalue α p i.val = eigenvalue α q i.val) ∧
      0.04828627*α^2 < eigenvalue α q 3 - eigenvalue α p 3 := by
  obtain ⟨x,hx,h⟩ := Sobolev.localized
  refine ⟨x,hx,fun α ha => ?_⟩
  obtain ⟨p,q,a,b,c,d,e,f,g,k⟩ := h α ha
  refine ⟨p,q,a,b,c,d,e,f,fun i => ?_,?_⟩
  · rw [sobolev_agreement p ha,sobolev_agreement q ha]
    exact g i
  · rw [sobolev_agreement p ha,sobolev_agreement q ha]
    exact k

/-- Eigenvalues 1, 2 and 3 agree, while eigenvalue 4 separates the triangles. -/
theorem nonuniqueness (α : ℝ) (ha : 0 < α) :
    ∃ p q : V, Chart p ∧ Chart q ∧ scalene p ∧ scalene q ∧
      rightAngled p ∧ acute q ∧ ¬similar p q ∧ Sobolev.area q < Sobolev.area p ∧
      eigenvalue α p 0 = eigenvalue α q 0 ∧
      eigenvalue α p 1 = eigenvalue α q 1 ∧
      eigenvalue α p 2 = eigenvalue α q 2 ∧
      0.04828627*α^2 < eigenvalue α q 3 - eigenvalue α p 3 := by
  obtain ⟨x,_,h⟩ := localized_pair
  obtain ⟨p,q,a,b,c,d,e,f,g,k⟩ := h α ha
  exact ⟨_,_,p,q,a,b,c,d,e,f,g 0,g 1,g 2,k⟩
end
end Robin.Cartesian
#check Robin.Cartesian.nonuniqueness
#print axioms Robin.Cartesian.localized_pair
#print axioms Robin.Cartesian.nonuniqueness

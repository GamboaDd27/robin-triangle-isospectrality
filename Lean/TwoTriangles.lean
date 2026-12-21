import RobinH1
/-! Two scalene triangles with exactly the same first three Robin eigenvalues.
The angle tests use the side lengths and allow arbitrary relabellings. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open Robin.LocalPair
def scalene (p : V) := Function.Injective (sideSq p)
def rightAngled (p : V) := ∃ i, 2*sideSq p i = ∑ j, sideSq p j
def acute (p : V) := ∀ i, 2*sideSq p i < ∑ j, sideSq p j
def similar (p q : V) := ∃ (σ : Equiv.Perm (Fin 3)) (k : ℝ), 0 < k ∧
  ∀ i, sideSq q (σ i) = k * sideSq p i

theorem chart_scalene {p : V} (hp : Chart p) : scalene p := by
  obtain ⟨_,_,h,k⟩ := hp
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [sideSq] at e; linarith)

theorem right_angle {p : V} (h : p 2 = 0) : rightAngled p := by
  refine ⟨1,?_⟩
  simp [Fin.sum_univ_three,sideSq,h]
  ring

theorem all_acute {p : V} (hp : Chart p) (h : 0 < p 2) : acute p := by
  obtain ⟨hu,_,a,b⟩ := hp
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three,sideSq] <;> linarith [mul_pos hu h]

theorem distinct {p q : V} (h : rightAngled p) (k : acute q) : ¬similar p q := by
  obtain ⟨i,e⟩ := h
  rintro ⟨σ,c,_,hσ⟩
  have a := k (σ i)
  rw [←Equiv.sum_comp σ (sideSq q)] at a
  simp_rw [hσ] at a
  rw [←Finset.mul_sum,←e] at a
  linarith only [a]

def Pair (α : ℝ) (p q : V) : Prop :=
  Chart p ∧ Chart q ∧ scalene p ∧ scalene q ∧
  rightAngled p ∧ acute q ∧ ¬similar p q ∧ area q < area p ∧
  (∀ i : Fin 3, eigen α p i.val = eigen α q i.val) ∧
  0.04828627*α^2 < eigen α q 3 - eigen α p 3

theorem localized :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α → Pair α (α⁻¹ • A x) (α⁻¹ • B x) := by
  obtain ⟨x,hx,e⟩ := positive_triangles
  refine ⟨x,hx,fun α ha => ?_⟩
  obtain ⟨p,q,m,n,_,a,h,k⟩ := e α ha
  have r := right_angle m
  have s := all_acute q n
  refine ⟨p,q,chart_scalene p,chart_scalene q,r,s,distinct r s,
    div_lt_div_of_pos_right a (by norm_num),fun i => ?_,?_⟩
  · rw [eigen_eq α p,eigen_eq α q]
    exact h i
  · rw [eigen_eq α p,eigen_eq α q]
    exact k

theorem nonuniqueness (α : ℝ) (h : 0 < α) :
    ∃ p q : V, Chart p ∧ Chart q ∧ scalene p ∧ scalene q ∧
      rightAngled p ∧ acute q ∧ ¬similar p q ∧ area q < area p ∧
      (∀ i : Fin 3, eigen α p i.val = eigen α q i.val) ∧
      0.04828627*α^2 < eigen α q 3 - eigen α p 3 := by
  obtain ⟨x,_,e⟩ := localized
  exact ⟨_,_,e α h⟩
end
end Robin.Sobolev
#check Robin.Sobolev.nonuniqueness
#print axioms Robin.Sobolev.localized
#print axioms Robin.Sobolev.nonuniqueness

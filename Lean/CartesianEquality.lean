import CartesianCore
/-! The direct physical min-max values coincide with the eigenvalues
of the completed form for every positive parameter in the chart. -/
namespace Robin.Cartesian
open Robin.Sobolev Robin.Simplex Robin.Section Robin.Tri Robin.LocalPair Robin.DenseFrames
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 5000000

variable {p : V} {α : ℝ}
theorem spectrum (hp : Chart p) (ha : 0 < α) :
    ∃ μ, Nonempty (System reference.ref.M (reference.ref.q α p) μ) := by
  have h := chart_scale hp ha
  obtain ⟨μ,⟨s⟩⟩ := system h
  have e : reference.ref.q α p = α^2 • reference.ref.q 1 (α • p) := by
    simp only [Reference.q,reference.ref.gradient p hp _ ha,reference.ref.boundary p hp _ ha,
      one_smul,smul_add,smul_smul,mul_inv_cancel₀ (sq_pos_of_pos ha).ne']
    rw [one_mul,show α^2*α⁻¹=α by field_simp]
  rw [e]
  exact ⟨_,⟨s.scale _ (sq_nonneg _)⟩⟩

theorem energy_cont (α : ℝ) (p : V) :
    Continuous (fun f => reference.ref.q α p f f) := by
  have e (f : Space) : reference.ref.q α p f f =
      ‖grad p (proj 1 f) (proj 2 f)‖^2 + α * ∑ i, ρ p i * ‖edge i f‖^2 := by
    simp only [Reference.q,Domain.ref,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
    change inner ℝ (grad p (proj 1 f) (proj 2 f)) (grad p (proj 1 f) (proj 2 f)) +
      α * ∑ i : Fin 3, ρ p i * inner ℝ (edge i f) (edge i f) = _
    simp only [real_inner_self_eq_norm_sq]
  simp only [e,grad,two_sq,gx,gy,Fin.sum_univ_three]
  fun_prop

theorem threshold (hp : Chart p) (ha : 0 < α) (k : ℕ) (L : ℝ) :
    L ∈ levels α p k ↔ robin α p k < L := by
  obtain ⟨μ,⟨s⟩⟩ := spectrum hp ha
  unfold robin Reference.eigen
  rw [s.minmax]
  constructor
  · rintro ⟨U,hu,h⟩
    choose X hx using fun i => linked.trial p (hu i)
    exact DenseFrames.lower s ((compare hp hx).mpr h)
  · intro h
    have m : Continuous (fun f => reference.ref.M f f) := by
      change Continuous (fun f => inner ℝ (proj 0 f) (proj 0 f))
      fun_prop
    obtain ⟨X,hx,b⟩ := DenseFrames.upper s m (energy_cont α p) (linked.dense hp) h
    change ∀ i, ∃ u, linked p (X i) u at hx
    choose U hU using hx
    exact ⟨U,fun i => (hU i).1,(compare hp hU).mp b⟩

theorem agreement (hp : Chart p) (ha : 0 < α) (k : ℕ) :
    eigenvalue α p k = robin α p k := by
  unfold eigenvalue
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨_,(threshold hp ha k _).mpr (lt_add_one _)⟩
  · intro L h
    exact ((threshold hp ha k L).mp h).le
  · intro w hw
    obtain ⟨a,b,c⟩ := exists_between hw
    exact ⟨a,(threshold hp ha k _).mpr b,c⟩

theorem sobolev_agreement (hp : Chart p) (ha : 0 < α) (k : ℕ) :
    eigenvalue α p k = Sobolev.eigen α p k :=
  (agreement hp ha k).trans (Sobolev.eigen_eq α hp k).symm
end
end Robin.Cartesian
#print axioms Robin.Cartesian.agreement

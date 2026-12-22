import EdgeTrace
/-! The physical mass, Robin form and min–max values on the maximal
distributional space. There is no Jacobian factor in these definitions.
The value and derivative components live in L² of the plane with zero
extension. The traces live in L² of the unit interval. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
variable {p : V} (hp : Chart p)

def massPair (u v : W hp) : ℝ := inner ℝ u.val.1 v.val.1

def form (α : ℝ) (u v : W hp) : ℝ :=
  inner ℝ u.val.2.1 v.val.2.1 + inner ℝ u.val.2.2 v.val.2.2 +
  α * ∑ i, Real.sqrt (sideSq p i) * inner ℝ (edgeTrace hp i u) (edgeTrace hp i v)

def Solves (α L : ℝ) (u : W hp) : Prop :=
  ∀ v : W hp, form hp α v u = L * massPair hp v u

def Simple (α L : ℝ) : Prop :=
  ∃ u : W hp, massPair hp u u = 1 ∧ Solves hp α L u ∧
    ∀ v : W hp, Solves hp α L v → ∃ c : ℝ, v = c • u

/-- Physical min–max definition, indexed from zero. -/
def eigen (α : ℝ) (k : ℕ) : ℝ :=
  sInf {L | ∃ U : (Fin (k+1) → ℝ) →ₗ[ℝ] W hp, ∀ c,
    massPair hp (U c) (U c) = ∑ i, (c i)^2 ∧
    form hp α (U c) (U c) ≤ L * massPair hp (U c) (U c)}

theorem inner_triangle {f : Z} (g : Z) (h : Vanishes (triangle p) f) :
    inner ℝ f g = ∫ z in triangle p, g z * f z ∂μ := by
  rw [L2.inner_def,←integral_indicator (triangle_open p).measurableSet]
  apply integral_congr_ae
  unfold Vanishes at h
  filter_upwards [h] with z hz
  rw [Real.inner_apply]
  by_cases t : z ∈ triangle p
  · rw [Set.indicator_of_mem t,mul_comm]
  · rw [Set.indicator_of_notMem t,hz t,zero_mul]

theorem inner_edge (f g : EdgeL2) :
    inner ℝ f g = ∫ s in Set.Icc (0:ℝ) 1, g s * f s := by
  rw [L2.inner_def]
  rfl

/-- The unreduced weak Robin equation in Cartesian coordinates. Every
term is a physical integral, with arclength given by speed times ds. -/
theorem solves_integral (α L : ℝ) (u : W hp) :
    Solves hp α L u ↔ ∀ v : W hp,
      (∫ z in triangle p, u.val.2.1 z * v.val.2.1 z ∂μ) +
      (∫ z in triangle p, u.val.2.2 z * v.val.2.2 z ∂μ) +
      α * ∑ i, Real.sqrt (sideSq p i) *
        (∫ s in Set.Icc (0:ℝ) 1, edgeTrace hp i u s * edgeTrace hp i v s) =
      L * ∫ z in triangle p, u.val.1 z * v.val.1 z ∂μ := by
  apply forall_congr'
  intro v
  have hv := (mem_domain hp v.val).mp v.property
  have hx := hv.deriv (1,0)
  have hy := hv.deriv (0,1)
  rw [D_x] at hx
  rw [D_y] at hy
  rw [form,massPair,inner_triangle _ hx,inner_triangle _ hy,inner_triangle _ hv.value]
  simp only [inner_edge]

theorem mass_change (u v : W hp) :
    WeakModes.massPair (transfer hp u) (transfer hp v) = (p 0*p 1)⁻¹ * massPair hp u v := by
  rw [←chart_weight hp]
  exact pull_inner _ _ _

theorem form_change (α : ℝ) (u v : W hp) :
    WeakModes.formPair α p (transfer hp u) (transfer hp v) = (p 0*p 1)⁻¹ * form hp α u v := by
  rw [WeakModes.formPair,partial_x,partial_x,partial_y,partial_y,pull_inner,pull_inner,
      chart_weight,form]
  have h : (∑ i, Real.sqrt (sideSq p i)/(p 0*p 1) *
        inner ℝ (trace i (transfer hp u)) (trace i (transfer hp v))) =
      (p 0*p 1)⁻¹ * ∑ i, Real.sqrt (sideSq p i) *
        inner ℝ (edgeTrace hp i u) (edgeTrace hp i v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Edge.lift.inner_map_map (edgeTrace hp i u) (edgeTrace hp i v),edge_lift,edge_lift]
    change _ = _ * (Real.sqrt (sideSq p i) * inner ℝ
      (trace i (transfer hp u)) (trace i (transfer hp v)))
    ring
  rw [h]
  ring

/-- Include the square root of the Jacobian to preserve mass exactly. -/
def normalized : W hp ≃ₗ[ℝ] H1 :=
  (transfer hp).toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ H1
    (Real.sqrt (p 0*p 1)) (Real.sqrt_pos.mpr (jp hp)).ne')

theorem normalized_apply (u : W hp) :
    normalized hp u = Real.sqrt (p 0*p 1) • transfer hp u := rfl

include hp in
theorem cancel_jac (a : ℝ) :
    Real.sqrt (p 0*p 1) * (Real.sqrt (p 0*p 1) * ((p 0*p 1)⁻¹ * a)) = a := by
  have h : 0 < p 0*p 1 := jp hp
  rw [←mul_assoc,←sq,Real.sq_sqrt h.le,←mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

theorem ref_mass_smul (c : ℝ) (f g : H1) :
    WeakModes.massPair (c • f) (c • g) = c * (c * WeakModes.massPair f g) := by
  simp only [WeakModes.massPair,Submodule.coe_smul_of_tower,Prod.smul_fst,
    real_inner_smul_left,real_inner_smul_right]

theorem ref_form_smul (α c : ℝ) (f g : H1) :
    WeakModes.formPair α p (c • f) (c • g) = c * (c * WeakModes.formPair α p f g) := by
  have a (v : H1) : WeakModes.dx p (c • v) = c • WeakModes.dx p v := by
    change (1/p 0) • (c • v.val.2.1) = c • ((1/p 0) • v.val.2.1)
    module
  have b (v : H1) : WeakModes.dy p (c • v) = c • WeakModes.dy p v := by
    change (-(p 2)/(p 0*p 1)) • (c • v.val.2.1) + (1/p 1) • (c • v.val.2.2) =
      c • ((-(p 2)/(p 0*p 1)) • v.val.2.1 + (1/p 1) • v.val.2.2)
    module
  have d : (∑ i, Real.sqrt (sideSq p i)/(p 0*p 1) *
        inner ℝ (trace i (c • f)) (trace i (c • g))) =
      c * (c * ∑ i, Real.sqrt (sideSq p i)/(p 0*p 1) * inner ℝ (trace i f) (trace i g)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  rw [WeakModes.formPair,WeakModes.formPair,d,a,a,b,b]
  simp only [real_inner_smul_left,real_inner_smul_right]
  ring

theorem mass_eq (u v : W hp) :
    WeakModes.massPair (normalized hp u) (normalized hp v) = massPair hp u v := by
  rw [normalized_apply, normalized_apply,ref_mass_smul,mass_change,cancel_jac hp]

theorem form_eq (α : ℝ) (u v : W hp) :
    WeakModes.formPair α p (normalized hp u) (normalized hp v) = form hp α u v := by
  rw [normalized_apply,normalized_apply,ref_form_smul,form_change,cancel_jac hp]

theorem diag_mass (u : W hp) : Sobolev.mass (normalized hp u) = massPair hp u u := by
  rw [←mass_eq hp u u,WeakModes.massPair,real_inner_self_eq_norm_sq]
  rfl

theorem diag_form (α : ℝ) (u : W hp) : Sobolev.energy α p (normalized hp u) = form hp α u u := by
  rw [←WeakModes.form_diag,form_eq]

theorem agreement (α : ℝ) (k : ℕ) : eigen hp α k = Sobolev.eigen α p k := by
  unfold eigen Sobolev.eigen
  congr 1
  ext L
  constructor
  · rintro ⟨U,h⟩
    refine ⟨(normalized hp).toLinearMap.comp U,fun c => ?_⟩
    change Sobolev.mass (normalized hp (U c)) = _ ∧
      Sobolev.energy α p (normalized hp (U c)) ≤ L * Sobolev.mass (normalized hp (U c))
    rw [diag_mass,diag_form]
    exact h c
  · rintro ⟨U,h⟩
    refine ⟨(normalized hp).symm.toLinearMap.comp U,fun c => ?_⟩
    have t := h c
    rw [←(normalized hp).apply_symm_apply (U c),diag_mass,diag_form] at t
    exact t

theorem eigen_eq {α : ℝ} (hα : 0 < α) (k : ℕ) :
    eigen hp α k = Cartesian.eigenvalue α p k :=
  (agreement hp α k).trans (Cartesian.sobolev_agreement hp hα k).symm

theorem solves_iff (α L : ℝ) (u : W hp) :
    Solves hp α L u ↔ WeakModes.Solves α p L (normalized hp u) := by
  constructor
  · intro h f
    obtain ⟨v,rfl⟩ := (normalized hp).surjective f
    rw [form_eq,mass_eq,h v]
  · intro h v
    rw [←form_eq hp,←mass_eq hp,h]

end
end Robin.PDE
#print axioms Robin.PDE.eigen_eq
#print axioms Robin.PDE.solves_integral

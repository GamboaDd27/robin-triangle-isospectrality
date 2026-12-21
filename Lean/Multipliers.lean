import Construct
/-! Positive bounded multipliers separate the closed polynomial subspaces. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000

theorem extend (F : Space → ℝ) (c : Continuous F)
    (a : ∀ x y, F (x+y) = F x + F y) (b : ∀ (r : ℝ) x, F (r • x) = r * F x)
    (h : ∀ p, F (embed p) = 0) (f : Space) : F f = 0 := by
  have z : Submodule.span ℝ (Set.range embed) ≤
      LinearMap.ker (⟨⟨F,a⟩,b⟩ : Space →ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact h p
  have hz : (Submodule.span ℝ (Set.range embed) : Set Space) ⊆ {x | F x = 0} := fun _ hx => z hx
  exact closure_minimal hz (isClosed_eq c continuous_const) (dense f)

theorem orth (B : Space →L[ℝ] Z) (u : Z) (h : ∀ p, inner ℝ u (B (embed p)) = 0)
    (f : Space) : inner ℝ u (B f) = 0 :=
  extend (fun g => inner ℝ u (B g)) (by fun_prop)
    (by intros; rw [map_add,inner_add_right]) (by intros; rw [map_smul,real_inner_smul_right]) h f

theorem ae_regular : ∀ᵐ z : Pt ∂μ, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.2 ≠ 1-z.1 := by
  have skip (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
    rw [ae_iff]
    simp
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [skip 0] with x hx
    filter_upwards [skip 0,skip (1-x)] with y hy hxy
    exact ⟨hx,hy,hxy⟩
  · exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      ((measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_eq_fun measurable_snd (measurable_const.sub measurable_fst)).compl)

theorem test_weight (B : Space →L[ℝ] Z) (f : Space) (w : Pt → ℝ) (hw : Measurable w)
    (ok : ∀ᵐ z ∂μ, 0 < w z ∧ w z ≤ 1)
    (h : ∀ p : P, ∃ v : Z, (∀ᵐ z ∂μ, v z = w z * B (embed p) z) ∧ inner ℝ (B f) v = 0) :
    B f = 0 := by
  let g := B f
  have hm : MemLp (fun z => w z * g z) 2 μ := by
    refine (Lp.memLp g).of_le (hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [ok] with z hz
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos hz.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2
  let u := hm.toLp _
  have e : ∀ᵐ z ∂μ, u z = w z*g z := hm.coeFn_toLp
  have ho : inner ℝ u g = 0 := by
    apply orth B u _ f
    intro p
    obtain ⟨v,hv,h0⟩ := h p
    rw [←h0,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e,hv] with z he he'
    change inner ℝ (u z) (B (embed p) z) = inner ℝ (g z) (v z)
    rw [Real.inner_apply,Real.inner_apply,he,he']
    ring
  rw [L2.inner_def] at ho
  have pos : 0 ≤ᵐ[μ] (fun z => inner ℝ (u z) (g z)) := by
    filter_upwards [e,ok] with z he hz
    change 0 ≤ inner ℝ (u z) (g z)
    rw [Real.inner_apply,he,mul_assoc,←sq]
    exact mul_nonneg hz.1.le (sq_nonneg _)
  have van := (integral_eq_zero_iff_of_nonneg_ae pos (L2.integrable_inner u g)).mp ho
  apply Lp.ext
  filter_upwards [e,ok,van,Lp.coeFn_zero ℝ 2 μ] with z he hz hv h0
  change inner ℝ (u z) (g z) = 0 at hv
  rw [Real.inner_apply,he,mul_assoc] at hv
  rw [h0]
  exact eq_zero_of_mul_self_eq_zero ((mul_eq_zero.mp hv).resolve_left hz.1.ne')

end
end Robin.Simplex
#print axioms Robin.Simplex.test_weight

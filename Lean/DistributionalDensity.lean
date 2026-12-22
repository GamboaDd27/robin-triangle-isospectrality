import MolliBound
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Convergence of the smoothed and contracted restrictions. Only the
three components are extended by zero, never the derivative of an extension. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set Filter
open scoped ContDiff Topology Convolution
noncomputable section
set_option maxHeartbeats 2000000
namespace Molli

theorem move_le (n : ℕ) {z : Pt} (hz : z ∈ box) :
    dist (inward (eps n) z) z ≤ eps n := by
  have est (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |(1-eps n)*t+eps n/3-t| ≤ eps n := by
    have h := pos n
    have k := mul_le_of_le_one_right h.le ht.2
    have j := mul_nonneg h.le ht.1
    rw [abs_le]
    constructor <;> linarith
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (est _ hz.1) (est _ hz.2)

theorem close_smooth (g : Pt → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (G : Z) (hG : ⇑G =ᵐ[μ] g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, Close η (S n G) g := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg) η hη
  filter_upwards [decay.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))] with n hn
  intro z hz
  let b := inward (eps n) z
  have a : S n G z = (K n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) b := by
    change (⇑G ⋆[mult, μ] K n) b = _
    have eq : (⇑G ⋆[mult, μ] K n) b = (g ⋆[mult, μ] K n) b := by
      rw [convolution_def,convolution_def]
      apply integral_congr_ae
      filter_upwards [hG] with y hy
      rw [hy]
    rw [eq, ← convolution_flip mult, convolution_def, convolution_def]
    apply integral_congr_ae
    filter_upwards with y
    exact mul_comm (g (b-y)) (K n y)
  rw [a, ← dist_eq_norm]
  apply dist_convolution_le hη.le (supp_eq n).subset (nonneg n) (unit n) hg.aestronglyMeasurable
  intro x hx
  apply le_of_lt
  apply h
  rw [Metric.mem_ball] at hx
  have m : dist b z ≤ eps n := move_le n hz
  change eps n < δ/2 at hn
  linarith [dist_triangle x b z]

theorem approx (f : Z) (hf : ZeroOff f) : Tendsto (fun n => R n f) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε/5
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨g,hc,hg,hu,hm⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by simp)
      (ENNReal.ofReal_ne_zero_iff.mpr hη)
  let G := hm.toLp g
  have hG : ⇑G =ᵐ[μ] g := hm.coeFn_toLp
  have d : ‖f-G‖ ≤ η := by
    rw [Lp.norm_def]
    apply ENNReal.toReal_le_of_le_ofReal hη.le
    have a : ⇑(f-G) =ᵐ[μ] ⇑f - g := by
      filter_upwards [Lp.coeFn_sub f G,hG] with y h k
      rw [h,Pi.sub_apply,Pi.sub_apply,k]
    rwa [eLpNorm_congr_ae a]
  obtain ⟨g₀,h₀⟩ := rep_exists .bulk hu
  have d₀ : ‖f-g₀‖ ≤ η := by
    refine le_trans (Lp.norm_le_norm_of_ae_le ?_) d
    unfold Reads at h₀
    unfold ZeroOff at hf
    filter_upwards [Lp.coeFn_sub f g₀,Lp.coeFn_sub f G,hG,h₀,hf,delta_ae]
      with y h k l m p q
    rw [h,k,Pi.sub_apply,Pi.sub_apply,l,m]
    change y ∈ delta ↔ y ∈ supportR .bulk at q
    by_cases t : y ∈ supportR .bulk
    · rw [indicator_of_mem t]
    · rw [indicator_of_notMem t,p (mt q.mp t),sub_zero,norm_zero]
      exact norm_nonneg _
  filter_upwards [close_smooth g hu hc G hG hη] with n hn
  have d₁ : dist (R n f) (R n G) ≤ 2*η := by
    rw [dist_eq_norm,sub]
    exact (bound n _).trans (by linarith)
  have d₂ : dist (R n G) g₀ ≤ η := by
    rw [dist_eq_norm]
    exact read_dist (reads n G) h₀ hη hn
  have d₃ : dist g₀ f ≤ η := by rw [dist_comm,dist_eq_norm]; exact d₀
  change dist (R n f) f < ε
  calc
    _ ≤ dist (R n f) (R n G) + dist (R n G) f := dist_triangle _ _ _
    _ ≤ 2*η + (η + η) := add_le_add d₁ ((dist_triangle _ g₀ _).trans (add_le_add d₂ d₃))
    _ < ε := by unfold η; linarith

def smoothing : InteriorSmoothing where
  S := S
  R := R
  r n := 1-eps n
  scale := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub decay
  smooth := smooth
  reads := reads
  approx := approx
  gradient := gradient
end Molli

/-- Equality of the completed smooth graph and the maximal distributional
graph on the reference simplex, with the three components zero off it. -/
theorem mem_iff_distributionalJet (v : Interior) : v ∈ hOne ↔ DistributionalJet v :=
  mem_iff_distributionalJet_of_smoothing Molli.smoothing v

end
end Robin.Sobolev
#print axioms Robin.Sobolev.mem_iff_distributionalJet

import DistributionalBridge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Smooth the zero extension, then evaluate at an inward point. All
derivative identities below are restricted to the original triangle. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set Filter
open scoped ContDiff Topology Convolution
noncomputable section
set_option maxHeartbeats 2000000

namespace Molli

def eps (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹
theorem pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
theorem small (n : ℕ) : eps n ≤ 1/2 := by
  rw [eps, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by simp)
theorem decay : Tendsto eps atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop

def bump (n : ℕ) : ContDiffBump (0 : Pt) :=
  ⟨eps n / 16, eps n / 8, by have := pos n; positivity, by linarith [pos n]⟩
def K (n : ℕ) := (bump n).normed μ
theorem reg (n : ℕ) : ContDiff ℝ ∞ (K n) := (bump n).contDiff_normed
theorem supp (n : ℕ) : HasCompactSupport (K n) := (bump n).hasCompactSupport_normed
theorem supp_eq (n : ℕ) : Function.support (K n) = Metric.ball 0 (eps n/8) :=
  (bump n).support_normed_eq
theorem unit (n : ℕ) : ∫ x, K n x ∂μ = 1 := (bump n).integral_normed
theorem nonneg (n : ℕ) (x : Pt) : 0 ≤ K n x := (bump n).nonneg_normed x
theorem integ (n : ℕ) : Integrable (K n) μ := (bump n).integrable_normed

abbrev mult := ContinuousLinearMap.mul ℝ ℝ
def smoothAt (n : ℕ) (f : Z) : Pt → ℝ := (⇑f ⋆[mult, μ] K n)
def S (n : ℕ) (f : Z) : Pt → ℝ := smoothAt n f ∘ inward (eps n)
theorem loc (f : Z) : LocallyIntegrable (⇑f) μ := (Lp.memLp f).locallyIntegrable (by norm_num)
theorem regAt (n : ℕ) (f : Z) : ContDiff ℝ ∞ (smoothAt n f) :=
  (supp n).contDiff_convolution_right mult (loc f) (reg n)
theorem smooth (n : ℕ) (f : Z) : ContDiff ℝ ∞ (S n f) :=
  (regAt n f).comp (by unfold inward; fun_prop)
def R (n : ℕ) (f : Z) := (rep_exists .bulk (smooth n f).continuous).choose
theorem reads (n : ℕ) (f : Z) : Reads .bulk (R n f) (S n f) :=
  (rep_exists .bulk (smooth n f).continuous).choose_spec

theorem restrict_int {f : Z} (hf : ZeroOff f) (w : Pt → ℝ) :
    (∫ y in delta, f y * w y ∂μ) = ∫ y, f y * w y ∂μ := by
  rw [setIntegral_congr_set delta_ae, ←integral_indicator (compact .bulk).measurableSet]
  apply integral_congr_ae
  unfold ZeroOff at hf
  filter_upwards [hf,delta_ae] with y hy hd
  change y ∈ delta ↔ y ∈ supportR .bulk at hd
  by_cases h : y ∈ supportR .bulk
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h,hy (mt hd.mp h),zero_mul]

theorem derivAt (n : ℕ) (f : Z) (z e : Pt) :
    fderiv ℝ (smoothAt n f) z e =
      ∫ y, f y * fderiv ℝ (K n) (z-y) e ∂μ := by
  have hh : ContDiff ℝ 1 (K n) := (reg n).of_le (by simp)
  have d := (supp n).hasFDerivAt_convolution_right mult (loc f) hh z
  have h := ((supp n).fderiv ℝ).convolutionExists_right
    (mult.precompR Pt) (loc f) (hh.continuous_fderiv one_ne_zero) z
  unfold smoothAt
  rw [d.fderiv, convolution_def, ContinuousLinearMap.integral_apply h]
  rfl

theorem inward_deriv (n : ℕ) (f : Z) (z e : Pt) :
    fderiv ℝ (S n f) z e =
    (1-eps n) * fderiv ℝ (smoothAt n f) (inward (eps n) z) e := by
  have di : HasFDerivAt (inward (eps n)) ((1-eps n) • ContinuousLinearMap.id ℝ Pt) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (1-eps n)).add_const (eps n/3,eps n/3)
  have d := ((regAt n f).differentiable (by simp) (inward (eps n) z)).hasFDerivAt.comp z di
  unfold S
  rw [d.fderiv]
  simp

theorem gradient (n : ℕ) (v : Interior) (hv : DistributionalJet v) :
    Reads .bulk ((1-eps n) • R n v.2.1) (sx (S n v.1)) ∧
    Reads .bulk ((1-eps n) • R n v.2.2) (sy (S n v.1)) := by
  have pair (z : Pt) (hz : z ∈ supportR .bulk) :
      S n v.2.1 z = fderiv ℝ (smoothAt n v.1) (inward (eps n) z) (1,0) ∧
      S n v.2.2 z = fderiv ℝ (smoothAt n v.1) (inward (eps n) z) (0,1) := by
    have h := kernel_pairings hv (pos n) (by linarith [small n]) hz (reg n)
      (by
        intro w hw
        apply Function.notMem_support.mp
        rw [supp_eq, Metric.mem_ball, dist_zero_right]
        exact not_lt.mpr hw.le)
    rw [restrict_int hv.dx,restrict_int hv.dy,restrict_int hv.val,restrict_int hv.val] at h
    rw [derivAt,derivAt]
    exact h
  constructor
  · have h := (reads n v.2.1).scale (1-eps n)
    unfold Reads at *
    filter_upwards [h] with z hz
    rw [hz]
    by_cases hm : z ∈ supportR .bulk
    · rw [indicator_of_mem hm, indicator_of_mem hm, Pi.smul_apply, smul_eq_mul,
        sx, inward_deriv, (pair z hm).1]
    · rw [indicator_of_notMem hm,indicator_of_notMem hm]
  · have h := (reads n v.2.2).scale (1-eps n)
    unfold Reads at *
    filter_upwards [h] with z hz
    rw [hz]
    by_cases hm : z ∈ supportR .bulk
    · rw [indicator_of_mem hm, indicator_of_mem hm, Pi.smul_apply, smul_eq_mul,
        sy, inward_deriv, (pair z hm).2]
    · rw [indicator_of_notMem hm,indicator_of_notMem hm]

end Molli
end
end Robin.Sobolev
#print axioms Robin.Sobolev.Molli.gradient

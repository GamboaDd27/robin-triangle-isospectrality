import InteriorKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! The affine contraction costs at most a factor of two in the L² norm.
We prove the required Jensen estimate by integrating a tangent line to t². -/
namespace Robin.Sobolev.Molli
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set Filter
open scoped ContDiff Topology Convolution
noncomputable section
set_option maxHeartbeats 2000000

theorem integral_sq (f : Z) : (∫ t, f t ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

theorem term (f : Z) (n : ℕ) (z : Pt) :
    Integrable (fun y => f y * K n (z-y)) μ :=
  (supp n).convolutionExists_right mult (loc f) (reg n).continuous z

def second (n : ℕ) (f : Z) := (fun y => f y ^ 2) ⋆[mult, μ] K n

theorem jensen (n : ℕ) (f : Z) (z : Pt) : (smoothAt n f z)^2 ≤ second n f z := by
  let a := smoothAt n f z
  have hi := (integ n).comp_sub_left z
  have hs : Integrable (fun y => f y ^ 2 * K n (z-y)) μ :=
    (supp n).convolutionExists_right mult (Lp.memLp f).integrable_sq.locallyIntegrable
      (reg n).continuous z
  have h := integral_mono (((term f n z).const_mul (2*a)).sub (hi.const_mul (a^2))) hs
    (by
      intro y
      simp only [Pi.sub_apply]
      nlinarith only [mul_nonneg (sq_nonneg (f y - a)) (nonneg n (z-y))])
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((term f n z).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub_left_eq_self,unit] at h
  change 2*a*a-a^2*1 ≤ second n f z at h
  change a^2 ≤ second n f z
  linarith

theorem bound (n : ℕ) (f : Z) : ‖R n f‖ ≤ 2*‖f‖ := by
  let r := 1-eps n
  let b : Pt := (eps n/3, eps n/3)
  have hr : 1/2 ≤ r := by unfold r; linarith [small n]
  have hr' : 0 < r := by linarith
  have hs : Integrable (second n f) μ :=
    (Lp.memLp f).integrable_sq.integrable_convolution mult (integ n)
  have he : (∫ z, second n f z ∂μ) = ‖f‖ ^ 2 := by
    unfold second
    rw [integral_convolution mult (Lp.memLp f).integrable_sq (integ n),unit,integral_sq]
    exact mul_one _
  apply le_of_sq_le_sq _ (by positivity)
  rw [← integral_sq]
  calc
    _ ≤ ∫ t, second n f (r • t + b) ∂μ := by
      apply integral_mono_ae (Lp.memLp _).integrable_sq ((hs.comp_add_right b).comp_smul hr'.ne')
      have h := reads n f
      unfold Reads at h
      filter_upwards [h] with t ht
      have hj := jensen n f (inward (eps n) t)
      change (R n f t)^2 ≤ second n f (inward (eps n) t)
      rw [ht]
      by_cases h' : t ∈ supportR .bulk
      · rw [indicator_of_mem h']
        exact hj
      · rw [indicator_of_notMem h',zero_pow (by decide : 2 ≠ 0)]
        exact (sq_nonneg _).trans hj
    _ = (r^2)⁻¹ * ‖f‖^2 := by
      rw [Measure.integral_comp_smul_of_nonneg μ (fun t => second n f (t+b)) r
        (hR:=hr'.le), integral_add_right_eq_self, he]
      simp [Pt,Module.finrank_prod]
    _ ≤ _ := by
      have a : (r^2)⁻¹ ≤ 4 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < r^2)]
        nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg ‖f‖)]

theorem sub (n : ℕ) (f g : Z) : R n f - R n g = R n (f-g) := by
  have h (x : Pt) : S n (f-g) x = S n f x - S n g x := by
    simp only [S, Function.comp_apply, smoothAt, mult, convolution_mul]
    rw [← integral_sub (term f n _) (term g n _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f g] with y hy
    rw [hy,Pi.sub_apply,sub_mul]
  apply Lp.ext
  have a := reads n f
  have b := reads n g
  have c := reads n (f-g)
  unfold Reads at *
  filter_upwards [Lp.coeFn_sub (R n f) (R n g),a,b,c] with z hz ha hb hc
  rw [hz,Pi.sub_apply,ha,hb,hc]
  by_cases hx : z ∈ supportR .bulk <;> simp [hx,h]
end
end Robin.Sobolev.Molli
#print axioms Robin.Sobolev.Molli.bound

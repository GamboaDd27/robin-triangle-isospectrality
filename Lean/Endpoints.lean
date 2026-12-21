import Beta
import Mathlib.Tactic.LinearCombination
/-! Trace control on a rescaled horizontal line by completing a square. -/
namespace Robin.Line
open Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

theorem endpoint_bound (u v : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (du : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt u (v x) x)
    (cv : ContinuousOn v (Icc (0:ℝ) 1)) :
    (∫ x in (0:ℝ)..1, u x)^2 ≤ (1/2+a/12)*(u 0^2 + u 1^2 +
      (1/a)*(∫ x in (0:ℝ)..1, v x^2)) := by
  let m := ∫ x in (0:ℝ)..1, u x
  let c := m/(1/2+a/12)
  let F (x : ℝ) := -(2*c*((x-1/2)*u x) + (c^2*a/3)*(x-1/2)^3)
  let D (x : ℝ) := -(2*c*(u x+(x-1/2)*v x) + c^2*a*(x-1/2)^2)
  have cu : ContinuousOn u (Icc (0:ℝ) 1) :=
    fun _ hx => (du _ hx).continuousAt.continuousWithinAt
  have deriv (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt F (D x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have t := (hasDerivAt_id' x).sub_const (1/2:ℝ)
    have h := ((((t.mul (du _ hx)).const_mul (2*c)).add ((t.pow 3).const_mul (c^2*a/3)))).neg
    convert h using 1
    simp only [D]
    push_cast
    ring
  have hD : IntervalIntegrable D volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    unfold D
    fun_prop
  have hi : IntervalIntegrable (fun x => (1/a)*v x^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (cv.pow 2)
  have hj : IntervalIntegrable (fun x => 2*c*u x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul cu
  have step : ∀ x ∈ Icc (0:ℝ) 1, D x ≤ (1/a)*v x^2 - 2*c*u x := by
    intro x _
    apply le_of_mul_le_mul_left _ ha
    unfold D
    rw [mul_sub,←mul_assoc a (1/a),mul_one_div,div_self ha.ne']
    linarith only [sq_nonneg (v x+a*c*(x-1/2))]
  have h := integral_mono_on zero_le_one hD (hi.sub hj) step
  rw [integral_eq_sub_of_hasDerivAt deriv hD,integral_sub hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have eq : c*(1/2+a/12)=m := div_mul_cancel₀ _ (by positivity)
  change F 1-F 0 ≤ (1/a)*(∫ x in (0:ℝ)..1, v x^2) - 2*c*m at h
  change m^2 ≤ _
  rw [←eq] at h ⊢
  unfold F at h
  have h' : c^2*(1/2+a/12) ≤ u 0^2 + u 1^2 + (1/a)*(∫ x in (0:ℝ)..1, v x^2) := by
    linarith only [h,sq_nonneg (u 0-c/2),sq_nonneg (u 1-c/2)]
  linarith only [mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ 1/2+a/12)]

end
end Robin.Line
#print axioms Robin.Line.endpoint_bound

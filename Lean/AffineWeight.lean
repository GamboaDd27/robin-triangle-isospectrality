import Beta
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
/-! A nonsingular proof of the weighted one-dimensional estimate.
For a centered function m, choose g satisfying (w g)' = w m with
g zero at both endpoints. The weight w may vanish at an endpoint. -/
namespace Robin.Line
open Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000
def k : ℝ := 3.14
def angle (t : ℝ) := k*(t-1/2)
def ell (t : ℝ) := -k * Real.sin (angle t) / Real.cos (angle t)

theorem log_deriv {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt ell (-k^2 - (ell x)^2) x := by
  have hp : Real.cos (angle x) ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo _).ne'
    unfold angle k
    constructor <;> linarith [hx.1,hx.2,Real.pi_gt_d2]
  have a : HasDerivAt angle k x := by
    have hh := (((hasDerivAt_id' x).sub_const (1/2:ℝ)).const_mul k)
    rw [mul_one] at hh
    exact hh
  have h := (a.sin.const_mul (-k)).div a.cos hp
  have he : -k^2 - (ell x)^2 = (-k * (Real.cos (angle x)*k)*Real.cos (angle x) -
      (-k * Real.sin (angle x))*(-Real.sin (angle x)*k))/Real.cos (angle x)^2 := by
    unfold ell
    field_simp
  rw [he]
  exact h

def bd (w b L g m : ℝ) := k^2 * ((w*L+b/2)*g^2) - 2*k^2 * (w*g*m)
def db (w b L g r m n : ℝ) :=
  k^2 * ((b*L+w*(-k^2-L^2))*g^2 + (w*L+b/2)*(2*g*r)) -
  2*k^2 * ((b*g+w*r)*m+(w*g)*n)

theorem algebra (w b L g r m n : ℝ) (hw : 0 ≤ w) (rel : w*(m-r) = b*g) :
    db w b L g r m n ≤ w*n^2 - 9.85*(w*m^2) := by
  have h : w*n^2 - k^2*(w*m^2) - db w b L g r m n =
      w*(n+k^2*g)^2 + k^2*w*(((m+r)/2-L*g)^2 + 3/4*(m-r)^2) := by
    unfold db
    linear_combination k^2*(L*g+r-2*m)*rel
  have a : 0 ≤ w*(n+k^2*g)^2 + k^2*w*(((m+r)/2-L*g)^2 + 3/4*(m-r)^2) := by positivity
  have ck : 9.85 ≤ k^2 := by norm_num [k]
  linarith only [h,a,mul_le_mul_of_nonneg_right ck (mul_nonneg hw (sq_nonneg m))]

theorem weighted (w g r m n : ℝ → ℝ) (b : ℝ)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w x)
    (dw : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt w b x)
    (dg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (r x) x)
    (dm : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt m (n x) x)
    (cr : ContinuousOn r (Icc (0:ℝ) 1)) (cn : ContinuousOn n (Icc (0:ℝ) 1))
    (rel : ∀ x ∈ Icc (0:ℝ) 1, w x*(m x-r x)=b*g x)
    (h0 : g 0 = 0) (h1 : g 1 = 0) :
    9.85*(∫ x in (0:ℝ)..1, w x*(m x)^2) ≤ ∫ x in (0:ℝ)..1, w x*(n x)^2 := by
  let F (x : ℝ) := bd (w x) b (ell x) (g x) (m x)
  let D (x : ℝ) := db (w x) b (ell x) (g x) (r x) (m x) (n x)
  have cL : ContinuousOn ell (Icc (0:ℝ) 1) :=
    fun _ hx => (log_deriv hx).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (Icc (0:ℝ) 1) := fun _ hx => (dw _ hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc (0:ℝ) 1) := fun _ hx => (dg _ hx).continuousAt.continuousWithinAt
  have cm : ContinuousOn m (Icc (0:ℝ) 1) := fun _ hx => (dm _ hx).continuousAt.continuousWithinAt
  have d (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt F (D x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have h := ((((dw _ hx).mul (log_deriv hx)).add_const (b/2)).mul
      ((dg _ hx).pow 2)).const_mul (k^2)
    have e := (((dw _ hx).mul (dg _ hx)).mul (dm _ hx)).const_mul (2*k^2)
    have hh := h.sub e
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hh
    exact hh
  have hd : IntervalIntegrable D volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    unfold D db
    fun_prop
  have a : IntervalIntegrable (fun x => w x*n x^2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact cw.mul (cn.pow 2)
  have e : IntervalIntegrable (fun x => 9.85*(w x*m x^2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (cw.mul (cm.pow 2))
  have t := integral_mono_on zero_le_one hd (a.sub e) (fun x hx =>
    algebra _ _ _ _ _ _ _ (hw x hx) (rel x hx))
  rw [integral_eq_sub_of_hasDerivAt d hd,integral_sub a e,intervalIntegral.integral_const_mul (9.85:ℝ) (fun x => w x*m x^2)] at t
  simpa [F,bd,h0,h1] using t

end
end Robin.Line
#print axioms Robin.Line.weighted

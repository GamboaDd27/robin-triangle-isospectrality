import Weak
import Mathlib.Analysis.InnerProductSpace.Basic
/-! Pointwise pullback estimates. The variable t can be any step up to
twice the box radius, including t=0. The map C represents the transpose
of the affine increment. y is the inverse transpose acting on z. -/
namespace Robin.LocalPair
open Finset
noncomputable section
set_option maxHeartbeats 4000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {t : ℝ}

structure Transform (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t : ℝ) where
  C : E →ₗ[ℝ] E
  z : E
  y : E
  equation : y + C y = z
  op : ∀ v, ‖C v‖ ≤ 4.8*t*‖v‖

namespace Transform
variable (w : Transform E t)

theorem shift (ht : 0 ≤ t) (hr : t ≤ 2*r) :
    ‖w.y-w.z‖ ≤ 4.81*t*‖w.z‖ := by
  have dy : ‖w.y-w.z‖ = ‖w.C w.y‖ := by rw [← w.equation,sub_add_cancel_left,norm_neg]
  have h : ‖w.y‖ ≤ 1.00001*‖w.z‖ := by
    have b := (norm_le_norm_sub_add w.y w.z)
    rw [dy] at b
    unfold r at hr
    linarith only [b,w.op w.y,mul_le_mul_of_nonneg_right hr (norm_nonneg w.y),norm_nonneg w.z]
  rw [dy]
  exact (w.op w.y).trans ((mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 4.8*t)).trans (by linarith [mul_nonneg ht (norm_nonneg w.z)]))

theorem second (ht : 0 ≤ t) (hr : t ≤ 2*r) :
    ‖w.y-w.z+w.C w.z‖ ≤ 24*t^2*‖w.z‖ := by
  have eq : w.y - w.z + w.C w.z = w.C (w.z-w.y) := by
    rw [map_sub,← w.equation]
    abel
  rw [eq]
  have h := w.op (w.z-w.y)
  rw [norm_sub_rev w.z w.y] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (w.shift ht hr)
    (by positivity : 0 ≤ 4.8*t)).trans (by linarith [mul_nonneg (sq_nonneg t) (norm_nonneg w.z)]))

theorem square_estimates (ht : 0 ≤ t) (hr : t ≤ 2*r) :
    |‖w.y‖^2-‖w.z‖^2| ≤ 10*t*‖w.z‖^2 ∧
    |‖w.y‖^2-‖w.z‖^2+2*inner ℝ w.z (w.C w.z)| ≤ 100*t^2*‖w.z‖^2 := by
  have p := w.shift ht hr
  have h2 := pow_le_pow_left₀ (norm_nonneg _) p 2
  have h := (abs_real_inner_le_norm w.z (w.y-w.z)).trans
    (mul_le_mul_of_nonneg_left p (norm_nonneg _))
  have k := (abs_real_inner_le_norm w.z (w.y-w.z+w.C w.z)).trans
    (mul_le_mul_of_nonneg_left (w.second ht hr) (norm_nonneg _))
  have e := norm_add_sq_real w.z (w.y-w.z)
  rw [add_sub_cancel] at e
  rw [inner_add_right] at k
  rw [abs_le] at h k
  have ht2 := mul_nonneg (sq_nonneg t) (sq_nonneg ‖w.z‖)
  have hy := sq_nonneg ‖w.y-w.z‖
  unfold r at hr
  have hs := mul_le_mul_of_nonneg_right hr (mul_nonneg ht (sq_nonneg ‖w.z‖))
  constructor
  · rw [abs_le]
    constructor <;> linarith only [e,h,hs,h2,hy,ht2]
  · rw [abs_le]
    constructor <;> linarith only [e,k,h2,hy,ht2]

theorem normal_estimates (ht : 0 ≤ t) (hr : t ≤ 2*r) (hz : ‖w.z‖ = 1) :
    |‖w.y‖-1| ≤ 10*t ∧ |‖w.y‖-1+inner ℝ w.z (w.C w.z)| ≤ 100*t^2 := by
  have h := (abs_norm_sub_norm_le w.y w.z).trans (w.shift ht hr)
  have j := (w.square_estimates ht hr).2
  rw [hz] at h j
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  rw [abs_le] at j
  refine ⟨by linarith,?_⟩
  rw [abs_le]
  constructor <;> linarith only [j,hh,sq_nonneg (‖w.y‖-1),sq_nonneg t]

end Transform
end
end Robin.LocalPair
#print axioms Robin.LocalPair.Transform.normal_estimates

import Deformation
/-! Combine the bulk transform with the three edge transforms. On the
physical triangle E may be the L² space of gradients and F the plane. -/
namespace Robin.LocalPair
open Finset
noncomputable section
set_option maxHeartbeats 3800000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {t a b : ℝ}

structure Pull (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (t a b : ℝ) where
  bulk : Transform E t
  side : Fin 3 → Transform F t
  weight : Fin 3 → ℝ
  pos : ∀ i, 0 ≤ weight i
  unit : ∀ i, ‖(side i).z‖ = 1
  source : a = ‖bulk.z‖^2 + ∑ i, weight i
  target : b = ‖bulk.y‖^2 + ∑ i, ‖(side i).y‖ * weight i

namespace Pull
variable (p : Pull E F t a b)

def edgeLin (j : Fin 3) :=
  inner ℝ (p.side j).z ((p.side j).C (p.side j).z) * p.weight j
def slope := -(2 * inner ℝ p.bulk.z (p.bulk.C p.bulk.z) + ∑ j, p.edgeLin j)

theorem change (ht : 0 ≤ t) (hr : t ≤ 2*r) (p : Pull E F t a b) :
    |b-a| ≤ 10*t*a := by
  have hb := (p.bulk.square_estimates ht hr).1
  have h : |∑ j, (‖(p.side j).y‖-1)*p.weight j| ≤ ∑ j, 10*t*p.weight j := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    rw [abs_mul,abs_of_nonneg (p.pos j)]
    exact mul_le_mul_of_nonneg_right ((p.side j).normal_estimates ht hr (p.unit j)).1 (p.pos j)
  simp only [sub_mul,one_mul,sum_sub_distrib,←mul_sum] at h
  have s := (abs_add_le _ _).trans (add_le_add hb h)
  rw [abs_le] at s ⊢
  constructor <;> linarith only [s,p.target,p.source,congrArg (fun x : ℝ => 10*t*x) p.source]

theorem linear (ht : 0 ≤ t) (hr : t ≤ 2*r) : |b-a-p.slope| ≤ 100*t^2*a := by
  have hb := (p.bulk.square_estimates ht hr).2
  have h : |∑ j, (‖(p.side j).y‖*p.weight j-p.weight j+p.edgeLin j)| ≤
      ∑ j, 100*t^2*p.weight j := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro j _
    have e := mul_le_mul_of_nonneg_right
      ((p.side j).normal_estimates ht hr (p.unit j)).2 (p.pos j)
    rw [← abs_of_nonneg (p.pos j),← abs_mul] at e
    rw [abs_of_nonneg (p.pos j)] at e
    simpa only [edgeLin,add_mul,sub_mul,one_mul] using e
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum] at h
  have s := (abs_add_le _ _).trans (add_le_add hb h)
  unfold slope
  rw [abs_le] at s ⊢
  constructor <;> linarith only [s,p.target,p.source,congrArg (fun x : ℝ => 100*t^2*x) p.source]

end Pull

theorem zero_cube : (0:V) ∈ Cube := by simpa [Cube] using rpos.le
theorem small_dist {x y : V} (hx : x ∈ Cube) (hy : y ∈ Cube) : dist y x ≤ 2*r := by
  rw [dist_eq_norm]
  exact (norm_sub_le y x).trans (by linarith [show ‖x‖ ≤ r from hx,show ‖y‖ ≤ r from hy])

end
end Robin.LocalPair
#print axioms Robin.LocalPair.Pull.linear

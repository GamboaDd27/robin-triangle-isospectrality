import GraphSpace
namespace Robin.Simplex
open Robin.Poly Robin.Tri
noncomputable section
set_option maxHeartbeats 500000
theorem product_control {Y : Type} [NormedAddCommGroup Y] (x : Vec 6 Y) :
    ‖x‖ ≤ ‖x 0‖+‖x 1‖+‖x 2‖+(‖x 3‖+‖x 4‖+‖x 5‖) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_six]
  have grow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2+b^2 ≤ (a+b)^2 := by
    nlinarith [mul_nonneg ha hb]
  have aux (a b c : Y) : ‖a‖^2+‖b‖^2+‖c‖^2 ≤ (‖a‖+‖b‖+‖c‖)^2 :=
    (add_le_add_left (grow _ _ (norm_nonneg a) (norm_nonneg b)) _).trans
      (grow _ _ (by positivity) (by positivity))
  rw [add_assoc (_+_+_+_),add_assoc (_+_+_),←add_assoc (‖x 3‖^2)]
  exact (add_le_add (aux _ _ _) (aux _ _ _)).trans (grow _ _ (by positivity) (by positivity))

theorem control (f : Space) :
    ‖f‖ ≤ ‖proj 0 f‖ + ‖proj 1 f‖ + ‖proj 2 f‖ + ∑ i : Fin 3, ‖edge i f‖ := by
  rw [Fin.sum_univ_three]
  exact product_control f.val

theorem pr0 (p : P) : proj 0 (embed p) = put .bulk p := rfl
theorem pr1 (p : P) : proj 1 (embed p) = put .bulk (ds p) := rfl
theorem pr2 (p : P) : proj 2 (embed p) = put .bulk (dt p) := rfl

def domain (inj : Function.Injective (proj 0)) (dim : ¬FiniteDimensional ℝ Space)
    (app : Compact.Approx (proj 0)) : Domain Space Z := by
  refine ⟨proj 0,proj 1,proj 2,edge,inj,dim,control,app,embed,?_,?_,?_,?_,dense⟩
  · intro a; rw [pr1,pr0]
  · intro a; rw [pr2,pr0]
  · intro a b; rw [pr0,pr0,pairing]
  · intro i a b; rw [side_eval,side_eval,pairing]

end
end Robin.Simplex
#print axioms Robin.Simplex.domain

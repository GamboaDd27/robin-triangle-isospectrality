import Positive
/-! Sharper constants for the audit, independent of a floating point solve. -/
namespace Robin.LocalPair
noncomputable section
set_option maxHeartbeats 3800000
variable {H E F G : Type} [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {S : V → ℕ → ℝ} {P : V → V} {s : Bool}

theorem exact_envelope {a b l : ℝ} (h : Row a b l) :
    |a-b-l| ≤ 23803 / 100000000000000 := by
  have d1 := quadratic (K:=4) h.dataA (by norm_num) (by norm_num)
  have d2 := quadratic (K:=4) h.dataB (by norm_num) (by norm_num)
  have x := h.mismatch
  have y := h.baseA
  have z := h.baseB
  have t := h.slope
  have u := h.remA
  have v := h.remB
  unfold r at t u v
  rw [abs_le] at d1 d2 x y z t u v ⊢
  constructor <;> linarith

theorem Family.fourth_error (a : Family H E F G S P s) {x : V} (hx : x ∈ Cube) :
    |S (P x) 3-center s 3| ≤ 13*0.00002^2 + 10*‖x‖*145 + 0.000000000001 := by
  have h := (a.side x hx).expand 3
  have d := quadratic (K:=13) h (by norm_num) (by norm_num [budget])
  let f := (a.witness 3).f
  change |a.Q x f f - S (P x) 3| ≤ 13*0.00002^2 at d
  have p : a.Q 0 f f ≤ 145 := by
    exact ((a.side x hx).mode 3).max
  have e : |a.Q 0 f f - center s 3| ≤ 0.000000000001 := (a.witness 3).base
  have u := Pull.change dist_nonneg (small_dist zero_cube hx) (a.pull 0 zero_cube x hx f)
  rw [dist_zero_right] at u
  have b := u.trans (mul_le_mul_of_nonneg_left p (by positivity))
  rw [abs_le] at d b e ⊢
  constructor <;> linarith

theorem center_fourth (a : Family H E F G S A false) (b : Family H E F G S B true) :
    0.04831527027 < S (B 0) 3 - S (A 0) 3 ∧ S (B 0) 3 - S (A 0) 3 < 0.04831529108 := by
  have u := a.fourth_error zero_cube
  have v := b.fourth_error zero_cube
  norm_num [center,abs_le] at u v
  constructor <;> linarith

theorem uniform_fourth (a : Family H E F G S A false) (b : Family H E F G S B true)
    {x : V} (hx : x ∈ Cube) : 0.04828627 < S (B x) 3 - S (A x) 3 := by
  have u := a.fourth_error hx
  have v := b.fourth_error hx
  have h : ‖x‖ ≤ 1/100000000 := hx
  norm_num [center,abs_le] at u v
  linarith

end
end Robin.LocalPair
#print axioms Robin.LocalPair.exact_envelope
#print axioms Robin.LocalPair.center_fourth
#print axioms Robin.LocalPair.uniform_fourth

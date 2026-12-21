import LocalPair
/-!
Quadratic Rayleigh error from spectral data, with explicit uniform constants.
The hypotheses expose the estimates about the actual PDE that are still needed.
-/
namespace Robin.LocalPair
set_option maxHeartbeats 3500000

-- The fourth mode uses the weaker ratio bound 12 instead of 3.9.
structure Expansion (ev ρ E b ε : ℝ) where
  μ : ℕ → ℝ
  z : ℕ → ℝ
  k : ℕ
  pos : ∀ j, 0 < μ j + 4
  target : μ k = ev
  close : |ev-E| ≤ 1/100
  away : ∀ j, j ≠ k → 14 ≤ |μ j-E|
  budget : ∀ j, j ≠ k → E+4 ≤ (b-1)*|μ j-E|
  summ : Summable (remSq μ z E 4)
  residual : ∑' j, remSq μ z E 4 j ≤ ε^2
  energySum : Summable (fun j => ‖(μ j-ev)*(z j)^2‖)
  energy : ρ-ev = ∑' j, (μ j-ev)*(z j)^2

theorem quadratic {ev ρ E b ε K : ℝ} (d : Expansion ev ρ E b ε)
    (hk : 0 ≤ K) (hc : 1.001*b ≤ K) : |ρ-ev| ≤ K*ε^2 := by
  have pointwise (j : ℕ) : ‖(d.μ j-ev)*(d.z j)^2‖ ≤ K * remSq d.μ d.z E 4 j := by
    have hp := d.pos j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (d.z j))]
    unfold remSq
    by_cases hj : j = d.k
    · rw [hj,d.target,sub_self,abs_zero,zero_mul]
      have p := d.pos d.k
      rw [d.target] at p
      positivity
    · have h1 : |d.μ j-ev| ≤ 1.001*|d.μ j-E| := by
        have h := abs_sub_le (d.μ j) E ev
        rw [abs_sub_comm E ev] at h
        linarith [d.close,d.away j hj]
      have h2 : d.μ j+4 ≤ b*|d.μ j-E| := by
        linarith [le_abs_self (d.μ j-E),d.budget j hj]
      have h3 := mul_le_mul h1 h2 hp.le (by positivity)
      have h4 := mul_le_mul_of_nonneg_right hc (sq_nonneg (d.μ j-E))
      rw [← mul_assoc,← mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ hp]
      apply h3.trans
      rw [mul_mul_mul_comm,← sq,sq_abs]
      exact h4
  have hm := d.energySum.tsum_le_tsum pointwise (d.summ.mul_left K)
  rw [tsum_mul_left] at hm
  rw [d.energy,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm d.energySum).trans
    (hm.trans (mul_le_mul_of_nonneg_left d.residual hk))

-- One row of the two pullbacks. sA and sB are linear terms evaluated at x.
structure Row (a b l : ℝ) where
  EA : ℝ
  EB : ℝ
  pA : ℝ
  pB : ℝ
  qA : ℝ
  qB : ℝ
  sA : ℝ
  sB : ℝ
  dataA : Expansion a qA EA 3.9 0.0000054
  dataB : Expansion b qB EB 3.9 0.0000054
  mismatch : |EA-EB| ≤ 0.000000000001
  baseA : |pA-EA| ≤ 0.000000000001
  baseB : |pB-EB| ≤ 0.000000000001
  slope : |sA-sB-l| ≤ 3*0.000001*r
  remA : |qA-pA-sA| ≤ 100*86*r^2
  remB : |qB-pB-sB| ≤ 100*86*r^2

theorem row_bound {a b l : ℝ} (h : Row a b l) : |a-b-l| ≤ e := by
  have d1 := quadratic (K:=4) h.dataA (by norm_num) (by norm_num)
  have d2 := quadratic (K:=4) h.dataB (by norm_num) (by norm_num)
  have x := h.mismatch
  have y := h.baseA
  have z := h.baseB
  have s := h.slope
  have t := h.remA
  have u := h.remB
  unfold r at s t u
  unfold e
  rw [abs_le] at d1 d2 x y z s t u ⊢
  constructor <;> linarith

structure Fourth (a b : ℝ) where
  EA : ℝ
  EB : ℝ
  qA : ℝ
  qB : ℝ
  dataA : Expansion a qA EA 12 0.00002
  dataB : Expansion b qB EB 12 0.00002
  highA : EA ≤ 144.586796
  lowB : 144.635109 ≤ EB
  changeA : |qA-EA| ≤ 10*r*145+0.000000000001
  changeB : |qB-EB| ≤ 10*r*145+0.000000000001

theorem fourth_bound {a b : ℝ} (h : Fourth a b) : 0.048 < b-a := by
  have d1 := quadratic (K:=13) h.dataA (by norm_num) (by norm_num)
  have d2 := quadratic (K:=13) h.dataB (by norm_num) (by norm_num)
  have x := h.changeA
  have y := h.changeB
  unfold r at x y
  rw [abs_le] at x y d1 d2
  linarith [h.highA,h.lowB]

theorem from_expansions (fixed : Fixed) (F : V → V) (fourth : V → ℝ)
    (hc : ContinuousOn (fun x => F (A x) - F (B x)) Cube)
    (rows : ∀ x ∈ Cube, ∀ i, Row (F (A x) i) (F (B x) i) (L x i))
    (extra : ∀ x ∈ Cube, Fourth (fourth (A x)) (fourth (B x))) :
    ∃ x ∈ Cube, Chart (A x) ∧ Chart (B x) ∧ A x 2 = 0 ∧ 0 < B x 2 ∧
      DifferentShapes (A x) (B x) ∧ B x 0 * B x 1 < A x 0 * A x 1 ∧
      F (A x) = F (B x) ∧ 0.048 < fourth (B x)-fourth (A x) := by
  apply localized fixed F fourth hc _ (fun x hx => fourth_bound (extra x hx))
  intro x hx
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ e by norm_num [e])).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact row_bound (rows x hx i)

end Robin.LocalPair
#print axioms Robin.LocalPair.from_expansions

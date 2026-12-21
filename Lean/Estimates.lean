import Robin
/-! Scalar variational bounds and spectral estimates on sequences. -/
namespace Robin
set_option maxHeartbeats 1500000

theorem two_cross_terms {c : ℝ} (hc : 0 < c) (A B z : ℝ) :
    -(2*(A^2+B^2)/c) ≤ c*z^2-2*(A+B)*z := by
  rw [neg_le, le_div_iff₀ hc]
  nlinarith [sq_nonneg (c*z-A-B), sq_nonneg (A-B)]

theorem mass_only {L d : ℝ} (hc : 0 < 1 - L*d^2) (m z : ℝ) :
    -(L/(1-L*d^2)) * m^2 ≤ z^2 - L*(m+d*z)^2 := by
  rw [neg_mul, neg_le, div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [sq_nonneg ((1-L*d^2)*z-L*d*m)]

theorem shifted_trace {K M B a : ℝ}
    (hB : 0 ≤ B) (ha : a ≤ 2) (ht : B ≤ K/4 + 50*M) :
    K/2 + 100*M ≤ K-a*B+200*M ∧ B ≤ (K-a*B+200*M)/2 := by
  have h := mul_le_mul_of_nonneg_right ha hB
  constructor <;> linarith

noncomputable def remSq (μ z : ℕ → ℝ) (E s : ℝ) (i : ℕ) :=
  ((μ i-E)^2/(μ i+s)) * (z i)^2

noncomputable def outSq (μ z : ℕ → ℝ) (s : ℝ) (k i : ℕ) :=
  if i = k then 0 else (μ i+s)*(z i)^2

theorem near_mode {μ z : ℕ → ℝ} {E s : ℝ}
    (hpos : ∀ i, 0 < μ i+s) (hE : E+s ≤ 235)
    (hm : Summable (fun i => (z i)^2))
    (hmass : 99/100 ≤ ∑' i, (z i)^2)
    (hs : Summable (remSq μ z E s))
    (hres : (∑' i, remSq μ z E s i) ≤ (1/25000 : ℝ)^2) :
    ∃ i, |μ i-E| < 1/100 := by
  by_contra hn
  have hterm (i : ℕ) : (z i)^2 ≤ 2350100 * remSq μ z E s i := by
    have hd : (1:ℝ)/100 ≤ |μ i-E| :=
      le_of_not_gt (fun h => hn ⟨i,h⟩)
    have hq : μ i+s ≤ 2350100*(μ i-E)^2 := by
      have h1 := mul_le_mul_of_nonneg_right hd (abs_nonneg (μ i-E))
      have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) hd 2
      rw [← sq, sq_abs] at h1
      rw [sq_abs] at h2
      linarith [le_abs_self (μ i-E)]
    have h3 : (1:ℝ) ≤ 2350100*((μ i-E)^2/(μ i+s)) := by
      rw [← mul_div_assoc, le_div_iff₀ (hpos i),one_mul]
      exact hq
    unfold remSq
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) h3
  have hbound := hm.tsum_le_tsum hterm (hs.mul_left 2350100)
  rw [tsum_mul_left] at hbound
  linarith

theorem outside_bound {μ z : ℕ → ℝ} {k : ℕ} {g K E s ε : ℝ}
    (hpos : ∀ i, 0 < μ i+s) (hK : 1 ≤ K)
    (hE : E+s ≤ (K-1)*g) (hg : ∀ i, i ≠ k → g ≤ |μ i-E|)
    (hout : Summable (outSq μ z s k))
    (hs : Summable (remSq μ z E s))
    (hr : (∑' i, remSq μ z E s i) ≤ ε^2) :
    (∑' i, outSq μ z s k i) ≤ (K*ε)^2 := by
  have hterm (i : ℕ) : outSq μ z s k i ≤ K^2 * remSq μ z E s i := by
    have hp := hpos i
    unfold outSq remSq
    split
    · positivity
    · rename_i hne
      have hu : μ i+s ≤ K*|μ i-E| := by
        have h := mul_le_mul_of_nonneg_left (hg i hne) (sub_nonneg.mpr hK)
        linarith [le_abs_self (μ i-E)]
      have hv := pow_le_pow_left₀ hp.le hu 2
      rw [mul_pow,sq_abs] at hv
      rw [← mul_assoc, ← mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ hp,← sq]
      exact hv
  have hh := hout.tsum_le_tsum hterm (hs.mul_left (K^2))
  rw [tsum_mul_left] at hh
  rw [mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg K))

theorem ordered_three {μ : ℕ → ℝ} (h : Monotone μ) {x y z L : ℝ}
    (h1 : x+1 < y) (h2 : y+1 < z) (h3 : z+1 < L) (h4 : L ≤ μ 3)
    (a : ∃ i, |μ i-x| < 1/100) (b : ∃ i, |μ i-y| < 1/100)
    (c : ∃ i, |μ i-z| < 1/100) :
    |μ 0-x| < 1/100 ∧ |μ 1-y| < 1/100 ∧ |μ 2-z| < 1/100 := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨k,hk⟩ := c
  have hij : i < j := by
    by_contra! he
    linarith [(abs_lt.mp hi).2,(abs_lt.mp hj).1,h he]
  have hjk : j < k := by
    by_contra! he
    linarith [(abs_lt.mp hj).2,(abs_lt.mp hk).1,h he]
  have hk3 : k < 3 := by
    by_contra! he
    linarith [(abs_lt.mp hk).2,h he]
  have ei : i = 0 := by omega
  have ej : j = 1 := by omega
  have ek : k = 2 := by omega
  subst i; subst j; subst k
  exact ⟨hi,hj,hk⟩

theorem round_entry {v w c D H K R scale radius ε : ℝ}
    (hs : 0 ≤ scale) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (he : |v-w| ≤ D*(2*H)*R) (hr : R ≤ K*ε)
    (hc : |scale*w-c| ≤ 1/2)
    (hm : scale*(D*(2*H)*(K*ε))+1/2 ≤ radius) :
    Near (scale*v) c radius := by
  have h := he.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  refine (abs_sub_le (scale*v) (scale*w) c).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg hs]
  exact (add_le_add (mul_le_mul_of_nonneg_left h hs) hc).trans hm

end Robin

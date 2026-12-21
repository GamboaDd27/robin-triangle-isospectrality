import Transport
/-!
Order the four windows, prove separation from all other eigenvalues, and build
the spectral inputs used by the quadratic estimate. The fifth eigenvalue is
handled by the strip argument, independent of finite-element software.
-/
namespace Robin.LocalPair
noncomputable section
set_option maxHeartbeats 3500000

structure Side (μ : ℕ → ℝ) (s : Bool) where
  mono : Monotone μ
  pos : ∀ j, 0 < μ j+4
  slices : Slices μ
  mode : ∀ i, Trial μ s i

variable {μ : ℕ → ℝ} {s : Bool}

theorem centers_order (s : Bool) :
    center s 0 + 27.01 < center s 1 ∧ center s 1 + 41.01 < center s 2 ∧
    center s 2 + 58.01 < center s 3 ∧ center s 3 + 14 < 159 := by
  cases s <;> norm_num [center]

theorem Side.hits (w : Side μ s) (a : Fin 4) : |μ a.val-center s a| < 1/100 := by
  obtain ⟨i,hi⟩ := inclusion w.pos (w.mode 0)
  obtain ⟨j,hj⟩ := inclusion w.pos (w.mode 1)
  obtain ⟨k,hk⟩ := inclusion w.pos (w.mode 2)
  obtain ⟨l,hl⟩ := inclusion w.pos (w.mode 3)
  obtain ⟨x,y,z,t⟩ := centers_order s
  have h4 := fifth w.mono w.slices
  have hij : i < j := by
    by_contra! h
    linarith [(abs_lt.mp hi).2,(abs_lt.mp hj).1,w.mono h]
  have hjk : j < k := by
    by_contra! h
    linarith [(abs_lt.mp hj).2,(abs_lt.mp hk).1,w.mono h]
  have hkl : k < l := by
    by_contra! h
    linarith [(abs_lt.mp hk).2,(abs_lt.mp hl).1,w.mono h]
  have hl4 : l < 4 := by
    by_contra! h
    linarith [(abs_lt.mp hl).2,w.mono h]
  have ei : i = 0 := by omega
  have ej : j = 1 := by omega
  have ek : k = 2 := by omega
  have el : l = 3 := by omega
  subst i; subst j; subst k; subst l
  have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact hi
  · exact hj
  · exact hk
  · exact hl

def sep (a : Fin 4) : ℝ := if a=3 then 14 else if a=2 then 41 else 27

theorem Side.gap (w : Side μ s) (a : Fin 4) (j : ℕ) (hj : j ≠ a.val) :
    sep a ≤ |μ j-center s a| := by
  obtain ⟨x,y,z,t⟩ := centers_order s
  have h4 := fifth w.mono w.slices
  have h0 : |μ 0-center s 0| < 1/100 := w.hits 0
  have h1 : |μ 1-center s 1| < 1/100 := w.hits 1
  have h2 : |μ 2-center s 2| < 1/100 := w.hits 2
  have h3 : |μ 3-center s 3| < 1/100 := w.hits 3
  rw [abs_lt] at h0 h1 h2 h3
  have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · apply le_trans _ (le_abs_self _)
    norm_num [sep]
    linarith [w.mono (show 1 ≤ j by omega)]
  · by_cases h : j ≤ 0
    · apply le_trans _ (neg_le_abs _)
      norm_num [sep]
      linarith [w.mono h]
    · apply le_trans _ (le_abs_self _)
      norm_num [sep]
      linarith [w.mono (show 2 ≤ j by omega)]
  · by_cases h : j ≤ 1
    · apply le_trans _ (neg_le_abs _)
      norm_num [sep]
      linarith [w.mono h]
    · apply le_trans _ (le_abs_self _)
      norm_num [sep]
      linarith [w.mono (show 3 ≤ j by omega)]
  · by_cases h : j ≤ 2
    · apply le_trans _ (neg_le_abs _)
      norm_num [sep]
      linarith [w.mono h]
    · apply le_trans _ (le_abs_self _)
      norm_num [sep]
      linarith [w.mono (show 4 ≤ j by omega)]

theorem budgets (s : Bool) (a : Fin 4) :
    14 ≤ sep a ∧ 1 ≤ budget a ∧ center s a + 4 ≤ (budget a-1)*sep a := by
  have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> cases s <;> norm_num [budget,center,sep]

def Side.expand (w : Side μ s) (a : Fin 4) :
    Expansion (μ a.val) (w.mode a).q (center s a) (budget a) (eps a) where
  μ := μ
  z := (w.mode a).z
  k := a.val
  target := rfl
  pos := w.pos
  close := (w.hits a).le
  away := fun j hj => (budgets s a).1.trans (w.gap a j hj)
  budget := fun j hj => (budgets s a).2.2.trans
    (mul_le_mul_of_nonneg_left (w.gap a j hj) (sub_nonneg.mpr (budgets s a).2.1))
  summ := (dual w.pos (w.mode a)).1
  residual := (dual w.pos (w.mode a)).2
  energySum := ((w.mode a).subtract (μ a.val)).1
  energy := ((w.mode a).subtract (μ a.val)).2

end
end Robin.LocalPair
#print axioms Robin.LocalPair.Side.expand

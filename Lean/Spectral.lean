import Endgame
/-!
The analytic interface for the certificate. The conversion of spectral
residual bounds into error boxes and of projected rows into signs is
inside Lean. No assertion here constructs Sobolev spaces or runs Python.
-/
namespace Robin
set_option maxHeartbeats 3000000

def triple (a b c : ℝ) : V := fun i => if i=0 then a else if i=1 then b else c
def Mat.get (C : Mat) (i : Fin 3) : V := if i=0 then triple C.a C.b C.c else
  if i=1 then triple C.d C.e C.f else triple C.g C.h C.i

def matOf (f : Fin 3 → V) : Mat :=
  ⟨f 0 0, f 0 1, f 0 2, f 1 0, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2⟩

theorem get_box {C : Mat} {r : ℝ} {f : Fin 3 → V}
    (h : ∀ i j, Near (f i j) (C.get i j) r) : Box (matOf f) C r :=
  ⟨h 0 0,h 0 1,h 0 2,h 1 0,h 1 1,h 1 2,h 2 0,h 2 1,h 2 2⟩

theorem factor_det (f : Fin 3 → V) (u v : V) :
    det (matOf (fun i j => u i * f i j * v j)) =
    (u 0*u 1*u 2*v 0*v 1*v 2)*det (matOf f) := by
  simp only [det, matOf]
  ring

structure Bounds where
  s : ℝ
  ε : ℝ
  H : ℝ
  B : ℝ
  k : ℝ
  g : ℝ
  m : ℝ
  r : ℝ

noncomputable def negB : Bounds := ⟨200,1/25000,16,5,31,8,100,21⟩
noncomputable def posB : Bounds := ⟨4,1/50000,11,2,9,14,1000,9⟩

structure Valid (b : Bounds) (E : V) (L : ℝ) : Prop where
  eps0 : 0 ≤ b.ε
  eps : b.ε ≤ 1/25000
  good : 1 ≤ b.k
  mult : 0 ≤ b.m
  bil : 0 ≤ b.B
  norm : 0 ≤ b.H
  goal : b.m*(b.B*(2*b.H)*(b.k*b.ε))+1/2 ≤ b.r
  gap : 1 ≤ b.g
  sep01 : E 0+b.g+1/100 < E 1
  sep12 : E 1+b.g+1/100 < E 2
  sep23 : E 2+b.g < L
  top : E 2+b.s ≤ 235
  budget : E 2+b.s ≤ (b.k-1)*b.g

-- wt i j is the L² coefficient of witness i in eigenfunction j.
-- W and Z give unscaled forms on the witness and its projection, respectively.
structure Inputs (F : V → V) (P : V) (C : Mat) (b : Bounds) (E : V) (L : ℝ) where
  μ : ℕ → ℝ
  wt : Fin 3 → ℕ → ℝ
  R : V
  W : Fin 3 → V
  Z : Fin 3 → V
  shifted : ∀ j, 0 < μ j+b.s
  mono : Monotone μ
  fourth : L ≤ μ 3
  massSum : ∀ i, Summable (fun j => (wt i j)^2)
  mass : ∀ i, 99/100 ≤ ∑' j, (wt i j)^2
  remSum : ∀ i, Summable (remSq μ (wt i) (E i) b.s)
  dual : ∀ i, (∑' j, remSq μ (wt i) (E i) b.s j) ≤ b.ε^2
  outSum : ∀ i : Fin 3, Summable (outSq μ (wt i) b.s i.val)
  distance : ∀ i : Fin 3, (R i)^2 = ∑' j, outSq μ (wt i) b.s i.val j
  rounded : ∀ i j, |b.m * W i j-C.get i j| ≤ 1/2
  estimate : ∀ i j, |Z i j-W i j| ≤ b.B*(2*b.H)*R i
  derivative : (∀ i : Fin 3, |μ i.val-E i| < 1/100) →
    (∀ i : Fin 3, ∀ j : ℕ, j ≠ i.val → b.g ≤ |μ j-E i|) →
    (∀ i, R i ≤ b.k*b.ε) →
    ∃ (D : Der) (u v : V), HasFDerivAt F D P ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      jac D = matOf (fun i j => u i * (b.m * Z i j) * v j)

variable {F : V → V} {P : V} {C : Mat} {b : Bounds} {E : V} {L : ℝ}

theorem Valid.last (h : Valid b E L) (i : Fin 3) : E i ≤ E 2 := by
  have ha := h.gap
  have hb := h.sep01
  have hc := h.sep12
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> linarith

theorem hits (h : Valid b E L) (d : Inputs F P C b E L) :
    ∀ i : Fin 3, |d.μ i.val-E i| < 1/100 := by
  have search (i : Fin 3) : ∃ j, |d.μ j-E i| < 1/100 := by
    apply near_mode d.shifted (le_trans (add_le_add_left (h.last i) b.s) h.top)
      (d.massSum i) (d.mass i) (d.remSum i)
    exact (d.dual i).trans (pow_le_pow_left₀ h.eps0 h.eps 2)
  obtain ⟨hx,hy,hz⟩ := ordered_three d.mono (x := E 0) (y := E 1) (z := E 2)
    (by linarith [h.gap,h.sep01]) (by linarith [h.gap,h.sep12]) (by linarith [h.gap,h.sep23])
    d.fourth (search 0) (search 1) (search 2)
  intro i
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz

theorem gaps (h : Valid b E L) (d : Inputs F P C b E L) :
    ∀ i : Fin 3, ∀ j : ℕ, j ≠ i.val → b.g ≤ |d.μ j-E i| := by
  have h0 : |d.μ 0-E 0| < 1/100 := hits h d 0
  have h1 : |d.μ 1-E 1| < 1/100 := hits h d 1
  have h2 : |d.μ 2-E 2| < 1/100 := hits h d 2
  obtain ⟨_,u⟩ := abs_lt.mp h0
  obtain ⟨v,w⟩ := abs_lt.mp h1
  obtain ⟨x,_⟩ := abs_lt.mp h2
  intro i j hj
  have ha := h.sep01
  have hb := h.sep12
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · apply le_trans _ (le_abs_self _)
    linarith [d.mono (show 1 ≤ j by omega)]
  · by_cases hj0 : j=0
    · subst j
      apply le_trans _ (neg_le_abs _)
      linarith
    · apply le_trans _ (le_abs_self _)
      linarith [d.mono (show 2 ≤ j by omega)]
  · by_cases hj0 : j≤1
    · apply le_trans _ (neg_le_abs _)
      linarith [d.mono hj0]
    · apply le_trans _ (le_abs_self _)
      linarith [d.mono (show 3 ≤ j by omega),h.sep23,d.fourth]

theorem projection (h : Valid b E L) (d : Inputs F P C b E L) (i : Fin 3) : d.R i ≤ b.k*b.ε := by
  have hh := outside_bound d.shifted h.good (le_trans (add_le_add_left (h.last i) b.s) h.budget)
    (gaps h d i) (d.outSum i) (d.remSum i) (d.dual i)
  rw [← d.distance] at hh
  nlinarith [mul_nonneg (show 0 ≤ b.k by linarith [h.good]) h.eps0]

theorem endpoint (h : Valid b E L) (d : Inputs F P C b E L) : Endpoint F P C b.r := by
  obtain ⟨D,u,v,der,hu,hv,mat⟩ := d.derivative (hits h d) (gaps h d) (projection h d)
  refine ⟨D,matOf (fun i j => b.m*d.Z i j),u 0*u 1*u 2*v 0*v 1*v 2,der,?_,?_,?_⟩
  · apply get_box
    intro i j
    exact round_entry h.mult h.bil h.norm (d.estimate i j) (projection h d i)
      (d.rounded i j) h.goal
  · exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (hu 0) (hu 1)) (hu 2)) (hv 0)) (hv 1)) (hv 2)
  · rw [mat]
    exact factor_det (fun i j => b.m*d.Z i j) u v

def en₀ := triple (-5.456828) 9.519038 34.666753
def en₁ := triple (-40.119042) (-21.721522) 3.816864
def ep₀ := triple 8.84045987 34.16015747 60.34709675
def ep₁ := triple 24.65095008 57.82355011 105.12743705

theorem valN0 : Valid negB en₀ 45 := by constructor <;> norm_num [negB,en₀,triple]
theorem valN1 : Valid negB en₁ 12 := by constructor <;> norm_num [negB,en₁,triple]
theorem valP0 : Valid posB ep₀ 75 := by constructor <;> norm_num [posB,ep₀,triple]
theorem valP1 : Valid posB ep₁ 130 := by constructor <;> norm_num [posB,ep₁,triple]

theorem from_negative_data (deg : DegreeRules) (hF : ContinuousOn F {p | Chart p})
    (a : Inputs F n₀ Nsmall negB en₀ 45) (b : Inputs F n₁ Nlarge negB en₁ 12) :
    Matches F n₀ n₁ := negative deg hF (endpoint valN0 a) (endpoint valN1 b)

theorem from_positive_data (deg : DegreeRules) (hF : ContinuousOn F {p | Chart p})
    (a : Inputs F p₀ Pwide posB ep₀ 75) (b : Inputs F p₁ Pthin posB ep₁ 130) :
    Matches F p₀ p₁ := positive deg hF (endpoint valP0 a) (endpoint valP1 b)

end Robin
#print axioms Robin.from_negative_data
#print axioms Robin.from_positive_data

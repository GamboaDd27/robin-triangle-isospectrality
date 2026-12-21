import Multipliers
/-! Multiplication by s, t and 1-s-t. The weights are one off their support. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000

def X (p : P) : P := p.map (0 :: ·)
def Y (p : P) : P := [] :: p

theorem timesX (p : P) (x y : ℝ) : poly (X p) x y = x*poly p x y := by
  have aux (l : List ℤ) (i j : ℕ) : eval (rowTerms (i+1) j l) x y =
      x*eval (rowTerms i j l) x y := by
    induction l generalizing i with
    | nil => simp [rowTerms,eval]
    | cons a l ih =>
      change unitTerm ⟨i+1,j,a⟩ x y + eval (rowTerms (i+1+1) j l) x y =
        x * (unitTerm ⟨i,j,a⟩ x y + eval (rowTerms (i+1) j l) x y)
      rw [ih (i+1)]
      simp only [unitTerm,pow_succ]
      ring
  suffices h : ∀ j, eval (termsAt j (X p)) x y = x*eval (termsAt j p) x y from h 0
  intro j
  induction p generalizing j with
  | nil => simp [X,termsAt,eval]
  | cons a p ih =>
    rw [show X (a::p)=(0::a)::X p from rfl,termsAt,termsAt,eval_append,eval_append]
    simp only [Pi.add_apply,ih]
    change unitTerm ⟨0,j,0⟩ x y + eval (rowTerms (0+1) j a) x y + _ = _
    rw [aux a 0]
    simp [unitTerm,mul_add]

theorem timesY (p : P) (x y : ℝ) : poly (Y p) x y = y*poly p x y := by
  have aux (l : List ℤ) (i j : ℕ) : eval (rowTerms i (j+1) l) x y =
      y*eval (rowTerms i j l) x y := by
    induction l generalizing i with
    | nil => simp [rowTerms,eval]
    | cons a l ih =>
      change unitTerm ⟨i,j+1,a⟩ x y + eval (rowTerms (i+1) (j+1) l) x y =
        y * (unitTerm ⟨i,j,a⟩ x y + eval (rowTerms (i+1) j l) x y)
      rw [ih]
      simp only [unitTerm,pow_succ]
      ring
  suffices h : ∀ j, eval (termsAt (j+1) p) x y = y*eval (termsAt j p) x y from h 0
  intro j
  induction p generalizing j with
  | nil => simp [termsAt,eval]
  | cons a p ih =>
    rw [termsAt,termsAt,eval_append,eval_append]
    simp only [Pi.add_apply,ih,aux,mul_add]

def bubble (r : Region) (p : P) : Z := put r p - put r (X p) - put r (Y p)
def safe (r : Region) (w : Pt → ℝ) (z : Pt) :=
  open scoped Classical in if z ∈ supportR r then w z else 1
theorem safe_meas (r : Region) (w : Pt → ℝ) (h : Continuous w) : Measurable (safe r w) :=
  h.measurable.piecewise (compact r).measurableSet measurable_const

def xy (b : Bool) (z : Pt) := if b then z.2 else z.1
def shift (b : Bool) := if b then Y else X
def wgt (b : Bool) (z : Pt) := xy b z * (1-z.1-z.2)

theorem pos_wgt (b : Bool) : ∀ᵐ z ∂μ,
    0 < safe .bulk (wgt b) z ∧ safe .bulk (wgt b) z ≤ 1 := by
  filter_upwards [ae_regular] with z h
  by_cases hz : z ∈ supportR .bulk
  · rw [safe,ite_eq_left hz]
    obtain ⟨⟨a,c⟩,d,e⟩ := hz
    change z.2 ≤ 1-z.1 at e
    have ha := lt_of_le_of_ne a h.1.symm
    have hd := lt_of_le_of_ne d h.2.1.symm
    have he := lt_of_le_of_ne e h.2.2
    have hp : 0 < xy b z ∧ xy b z ≤ 1 := by cases b <;> simp [xy] <;> constructor <;> linarith
    exact ⟨mul_pos hp.1 (by linarith),
      (mul_le_of_le_one_left (by linarith) hp.2).trans (by linarith)⟩
  · simp [safe,hz]

theorem bubble_ae (r : Region) (p : P) : ∀ᵐ z ∂μ, bubble r p z =
    extR r p z - extR r (X p) z - extR r (Y p) z := by
  unfold bubble
  filter_upwards [Lp.coeFn_sub (put r p - put r (X p)) (put r (Y p)),
    Lp.coeFn_sub (put r p) (put r (X p)),ae r p, ae r (X p),ae r (Y p)] with z h i j k l
  simp only [h,Pi.sub_apply,i,j,k,l]

theorem bubble_mult (b : Bool) (p : P) : ∀ᵐ z ∂μ, bubble .bulk (shift b p) z =
    safe .bulk (wgt b) z * put .bulk p z := by
  filter_upwards [bubble_ae .bulk (shift b p),ae .bulk p] with z h e
  rw [h,e]
  by_cases hz : z ∈ supportR .bulk
  · cases b <;> simp [safe,wgt,xy,extR,hz,atR,shift,timesX,timesY] <;> ring
  · simp [extR,hz]

theorem bubble_diag (p : P) : bubble .diagonal p = 0 := by
  apply Lp.ext
  filter_upwards [bubble_ae .diagonal p,Lp.coeFn_zero ℝ 2 μ] with z h e
  rw [h,e]
  by_cases hz : z ∈ supportR .diagonal <;> simp [extR,hz,atR,timesX,timesY]; ring

theorem bubble_left (p : P) : bubble .left (X p) = 0 := by
  apply Lp.ext
  filter_upwards [bubble_ae .left (X p),Lp.coeFn_zero ℝ 2 μ] with z h e
  rw [h,e]
  by_cases hz : z ∈ supportR .left <;> simp [extR,hz,atR,timesX,timesY]

theorem bubble_bottom (p : P) : bubble .bottom (Y p) = 0 := by
  apply Lp.ext
  filter_upwards [bubble_ae .bottom (Y p),Lp.coeFn_zero ℝ 2 μ] with z h e
  rw [h,e]
  by_cases hz : z ∈ supportR .bottom <;> simp [extR,hz,atR,timesX,timesY]

end
end Robin.Simplex
#print axioms Robin.Simplex.bubble_mult

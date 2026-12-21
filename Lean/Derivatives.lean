import Products
/-! The polynomial derivative arrays differentiate the real functions. -/
namespace Robin.Poly
noncomputable section
set_option maxHeartbeats 5000000

def dxTerm (z : Term) : Term := ⟨z.i-1,z.j,z.c*(z.i:ℤ)⟩
def dyTerm (z : Term) : Term := ⟨z.i,z.j-1,z.c*(z.j:ℤ)⟩

theorem dx_one (a : Term) (x y : ℝ) :
    HasDerivAt (fun s => unitTerm a s y) (unitTerm (dxTerm a) x y) x := by
  convert ((hasDerivAt_pow a.i x).const_mul ((a.c:ℝ)/denom)).mul_const (y^a.j) using 1 <;> try rfl
  unfold unitTerm dxTerm
  simp only [Int.cast_mul,Int.cast_natCast]
  ring
theorem dy_one (a : Term) (x y : ℝ) :
    HasDerivAt (unitTerm a x) (unitTerm (dyTerm a) x y) y := by
  convert (hasDerivAt_pow a.j y).const_mul (((a.c:ℝ)/denom)*x^a.i) using 1 <;> try rfl
  unfold unitTerm dyTerm
  simp only [Int.cast_mul,Int.cast_natCast]
  ring

theorem dx_eval (l : List Term) (x y : ℝ) :
    HasDerivAt (fun s => eval l s y) (eval (l.map dxTerm) x y) x := by
  induction l with
  | nil => exact hasDerivAt_const _ (0:ℝ)
  | cons a l ih => exact (dx_one a x y).add ih

theorem dy_eval (l : List Term) (x y : ℝ) :
    HasDerivAt (eval l x) (eval (l.map dyTerm) x y) y := by
  induction l with
  | nil => exact hasDerivAt_const _ (0:ℝ)
  | cons a l ih => exact (dy_one a x y).add ih

theorem dxRow (i j : ℕ) (l : List ℤ) :
    (rowTerms (i+1) j l).map dxTerm = rowTerms i j (derivRow (i+1) l) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [rowTerms,List.map_cons,derivRow,rowTerms,ih]
    rfl

theorem dyRow (i j : ℕ) (l : List ℤ) :
    (rowTerms i (j+1) l).map dyTerm =
      rowTerms i j (l.map fun z => z*((j+1:ℕ):ℤ)) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [rowTerms,List.map_cons,List.map_cons,rowTerms,ih]
    rfl

theorem eval_append (l k : List Term) : eval (l++k) = eval l + eval k := by
  simp only [eval,List.map_append,List.sum_append]

theorem dxRow0 (j : ℕ) (l : List ℤ) :
    eval ((rowTerms 0 j l).map dxTerm) = eval (rowTerms 0 j (derivRow 1 l.tail)) := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [rowTerms,List.map_cons,dxRow]
    change unitTerm (dxTerm ⟨0,j,a⟩)+_ = _
    have hz : unitTerm (dxTerm ⟨0,j,a⟩) = 0 := by
      funext x y
      simp [unitTerm,dxTerm]
    rw [hz,zero_add]; rfl

theorem dyRow0 (i : ℕ) (l : List ℤ) :
    eval ((rowTerms i 0 l).map dyTerm) = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [rowTerms,List.map_cons]
    change unitTerm (dyTerm ⟨i,0,a⟩)+eval _ = _
    rw [ih,add_zero]
    funext x y
    simp [unitTerm,dyTerm]

theorem dxAt (j : ℕ) (p : P) : eval ((termsAt j p).map dxTerm) = eval (termsAt j (ds p)) := by
  induction p generalizing j with
  | nil => rfl
  | cons a l ih =>
    rw [termsAt,List.map_append,eval_append,dxRow0,ih]
    change _ = eval (termsAt j (derivRow 1 a.tail :: ds l))
    rw [termsAt,eval_append]

theorem dyAt (j : ℕ) (p : P) :
    (termsAt (j+1) p).map dyTerm = termsAt j (derivRows (j+1) p) := by
  induction p generalizing j with
  | nil => rfl
  | cons a l ih => rw [termsAt,List.map_append,dyRow,ih,derivRows,termsAt]

theorem partial_s (p : P) (x y : ℝ) :
    HasDerivAt (fun s => poly p s y) (poly (ds p) x y) x := by
  have h := dx_eval (termsAt 0 p) x y
  rw [dxAt] at h
  exact h

theorem partial_t (p : P) (x y : ℝ) :
    HasDerivAt (poly p x) (poly (dt p) x y) y := by
  have h := dy_eval (termsAt 0 p) x y
  suffices e : eval ((termsAt 0 p).map dyTerm) = poly (dt p) by rw [e] at h; exact h
  cases p with
  | nil => rfl
  | cons a l =>
    rw [termsAt,List.map_append,eval_append,dyRow0,zero_add,dyAt]
    rfl
end
end Robin.Poly
#print axioms Robin.Poly.partial_s
#print axioms Robin.Poly.partial_t

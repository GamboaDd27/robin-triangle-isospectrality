import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Robust real determinant signs. No computed sign or numerical oracle is assumed. -/
namespace Robin
set_option maxHeartbeats 3000000

def Near (x c r : ℝ) : Prop := |x-c| ≤ r
variable {x y a b r s : ℝ}

theorem Near.plus (hx : Near x a r) (hy : Near y b s) :
    Near (x+y) (a+b) (r+s) := by
  unfold Near at *
  rw [show x+y-(a+b) = (x-a)+(y-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Near.minus (hx : Near x a r) (hy : Near y b s) :
    Near (x-y) (a-b) (r+s) := by
  unfold Near at *
  rw [show x-y-(a-b) = (x-a) + -(y-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx (by rwa [abs_neg]))

theorem Near.times (hx : Near x a r) (hy : Near y b s) :
    Near (x*y) (a*b) (r * |b|+|a| * s+r*s) := by
  unfold Near at *
  have hr := le_trans (abs_nonneg _) hx
  rw [show x*y-a*b = ((x-a)*b+a*(y-b))+(x-a)*(y-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hr

theorem Near.pos (hx : Near x a r) (h : r < a) : 0 < x := by
  unfold Near at hx
  linarith [(abs_le.mp hx).1]

theorem Near.neg (hx : Near x a r) (h : a+r < 0) : x < 0 := by
  unfold Near at hx
  linarith [(abs_le.mp hx).2]

structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ

def det (A : Mat) : ℝ :=
  A.a*A.e*A.i + A.b*A.f*A.g + A.c*A.d*A.h -
  (A.c*A.e*A.g + A.b*A.d*A.i + A.a*A.f*A.h)

structure Box (A C : Mat) (r : ℝ) : Prop where
  a : Near A.a C.a r
  b : Near A.b C.b r
  c : Near A.c C.c r
  d : Near A.d C.d r
  e : Near A.e C.e r
  f : Near A.f C.f r
  g : Near A.g C.g r
  h : Near A.h C.h r
  i : Near A.i C.i r

def er (a b c r : ℝ) := (r * |b|+|a| * r+r*r) * |c| + |a*b| * r + (r * |b|+|a| * r+r*r)*r
def rad (C : Mat) (r : ℝ) :=
  (er C.a C.e C.i r + er C.b C.f C.g r + er C.c C.d C.h r) +
  (er C.c C.e C.g r + er C.b C.d C.i r + er C.a C.f C.h r)

theorem Box.bound {A C : Mat} (B : Box A C r) :
    Near (det A) (det C) (rad C r) := by
  exact ((((B.a.times B.e).times B.i).plus ((B.b.times B.f).times B.g)).plus
    ((B.c.times B.d).times B.h)).minus
      ((((B.c.times B.e).times B.g).plus ((B.b.times B.d).times B.i)).plus
        ((B.a.times B.f).times B.h))

-- Centers in units of 1/100 for N and 1/1000 for P.
def Nsmall : Mat := ⟨353,136,155, -199,-2709,1564, -5569,-2328,1404⟩
def Nlarge : Mat := ⟨5686,-5567,4231, -718,1050,2229, -3912,-990,2379⟩
def Pwide : Mat := ⟨-5392,-4371,-1242, -18931,-35872,10971, -71705,-33899,-290⟩
def Pthin : Mat := ⟨-20172,-6656,-1087, -32916,-48556,918, -43670,-122098,5182⟩

theorem neg_small {A : Mat} (B : Box A Nsmall 21) : det A < 0 := by
  apply B.bound.neg
  norm_num [det,rad,er,Nsmall,abs_of_neg,abs_of_nonneg]

theorem neg_large {A : Mat} (B : Box A Nlarge 21) : 0 < det A := by
  apply B.bound.pos
  norm_num [det,rad,er,Nlarge,abs_of_neg,abs_of_nonneg]

theorem pos_wide {A : Mat} (B : Box A Pwide 9) : 0 < det A := by
  apply B.bound.pos
  norm_num [det,rad,er,Pwide,abs_of_neg,abs_of_nonneg]

theorem pos_thin {A : Mat} (B : Box A Pthin 9) : det A < 0 := by
  apply B.bound.neg
  norm_num [det,rad,er,Pthin,abs_of_neg,abs_of_nonneg]
end Robin

import Isolation
/-!
Assemble the localized theorem. Only the input data recorded below are
required. The fixed point principle, isolation, dual sum and geometry are
proved. The connection of the input to H¹ is an open formalization task.
-/
namespace Robin.LocalPair
noncomputable section
set_option maxHeartbeats 3800000

def colA : V := triple (-59.444378) (-104.435408) (-143.729400)
def colB : V := triple 60.347182 104.434216 140.905203
def colC : V := triple 5.093886 41.241573 109.460391

theorem rows_formula (x : V) (i : Fin 3) :
    L x i = colA i*x 0 + colB i*x 1 + colC i*x 2 := by
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num [L,colA,colB,colC,triple] <;> ring

structure Data (μ ν : ℕ → ℝ) (x : V) where
  a : Side μ false
  b : Side ν true
  duA : V
  duB : V
  dvB : V
  cA : ∀ i, |duA i-colA i| ≤ 0.000001
  cB : ∀ i, |-duB i-colB i| ≤ 0.000001
  cC : ∀ i, |-dvB i-colC i| ≤ 0.000001
  left : ∀ i : Fin 3, (a.mode i.castSucc).ell = duA i*x 0
  right : ∀ i : Fin 3, (b.mode i.castSucc).ell = duB i*x 1 + dvB i*x 2

variable {μ ν : ℕ → ℝ} {x : V}
theorem Data.slopes (w : Data μ ν x) (hx : x ∈ Cube) (i : Fin 3) :
    |(w.a.mode i.castSucc).ell-(w.b.mode i.castSucc).ell-L x i| ≤ 3*0.000001*r := by
  have t (k : Fin 3) (a : ℝ) (h : |a| ≤ 0.000001) : |a*x k| ≤ 0.000001*r := by
    rw [abs_mul]
    exact mul_le_mul h (by simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm x k).trans (show ‖x‖ ≤ r from hx)) (abs_nonneg _) (by norm_num)
  rw [w.left,w.right,rows_formula,show w.duA i*x 0 - (w.duB i*x 1 + w.dvB i*x 2) -
    (colA i*x 0 + colB i*x 1 + colC i*x 2) = (w.duA i-colA i)*x 0 +
    (-w.duB i-colB i)*x 1 + (-w.dvB i-colC i)*x 2 by ring]
  have j := add_le_add ((abs_add_le _ _).trans
    (add_le_add (t 0 _ (w.cA i)) (t 1 _ (w.cB i)))) (t 2 _ (w.cC i))
  exact ((abs_add_le _ _).trans j).trans (by linarith)

theorem small_mode {s : Bool} (w : Side μ s) (i : Fin 3) :
    |(w.mode i.castSucc).q-(w.mode i.castSucc).p-(w.mode i.castSucc).ell| ≤ 100*86*r^2 := by
  have hi : i.castSucc ≠ 3 := by intro e; have h := congrArg Fin.val e; change i.val = 3 at h; omega
  have hm := (w.mode i.castSucc).max
  simp only [top, ite_eq_right hi] at hm
  exact (w.mode i.castSucc).linear.trans
    ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 100*r^2)).trans (by linarith))

def first_expansion {s : Bool} (w : Side μ s) (i : Fin 3) :
    Expansion (μ i.val) (w.mode i.castSucc).q (center s i.castSucc) 3.9 0.0000054 := by
  have hi : i.castSucc ≠ 3 := by intro e; have h := congrArg Fin.val e; change i.val = 3 at h; omega
  have h := w.expand i.castSucc
  simp only [eps,budget,ite_eq_right hi] at h
  exact h

def Data.row (w : Data μ ν x) (hx : x ∈ Cube) (i : Fin 3) :
    Row (μ i.val) (ν i.val) (L x i) where
  EA := center false i.castSucc
  EB := center true i.castSucc
  pA := (w.a.mode i.castSucc).p
  pB := (w.b.mode i.castSucc).p
  qA := (w.a.mode i.castSucc).q
  qB := (w.b.mode i.castSucc).q
  sA := (w.a.mode i.castSucc).ell
  sB := (w.b.mode i.castSucc).ell
  dataA := first_expansion w.a i
  dataB := first_expansion w.b i
  mismatch := by
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [center, Fin.castSucc]
  baseA := (w.a.mode i.castSucc).base
  baseB := (w.b.mode i.castSucc).base
  slope := w.slopes hx i
  remA := small_mode w.a i
  remB := small_mode w.b i

theorem large_mode {s : Bool} (w : Side μ s) :
    |(w.mode 3).q-center s 3| ≤ 10*r*145+0.000000000001 := by
  have hm : (w.mode 3).p ≤ 145 := by simpa [top] using (w.mode 3).max
  exact (abs_sub_le _ (w.mode 3).p _).trans (add_le_add
    ((w.mode 3).change.trans (mul_le_mul_of_nonneg_left hm (by unfold r; positivity)))
    (w.mode 3).base)

def Data.lastMode (w : Data μ ν x) : Fourth (μ 3) (ν 3) where
  EA := center false 3
  EB := center true 3
  qA := (w.a.mode 3).q
  qB := (w.b.mode 3).q
  dataA := by simpa [budget,eps] using w.a.expand 3
  dataB := by simpa [budget,eps] using w.b.expand 3
  highA := by norm_num [center]
  lowB := by norm_num [center]
  changeA := large_mode w.a
  changeB := large_mode w.b

def first3 (S : V → ℕ → ℝ) (x : V) : V := fun i => S x i.val

theorem verified (S : V → ℕ → ℝ)
    (hc : ContinuousOn (fun x => first3 S (A x) - first3 S (B x)) Cube)
    (w : ∀ x ∈ Cube, Data (S (A x)) (S (B x)) x) :
    ∃ x ∈ Cube, Chart (A x) ∧ Chart (B x) ∧ A x 2 = 0 ∧ 0 < B x 2 ∧
      DifferentShapes (A x) (B x) ∧ B x 0 * B x 1 < A x 0 * A x 1 ∧
      first3 S (A x) = first3 S (B x) ∧ 0.048 < S (B x) 3-S (A x) 3 :=
  from_expansions fixed_cube (first3 S) (fun y => S y 3) hc
    (fun x hx i => (w x hx).row hx i) (fun x hx => (w x hx).lastMode)

end
end Robin.LocalPair
#print axioms Robin.LocalPair.verified

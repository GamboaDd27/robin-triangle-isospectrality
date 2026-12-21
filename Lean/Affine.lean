import RobinForms
/-!
An explicit sufficient condition for the operator estimate in Transform.op.
This also covers gradients in an L² product by taking X,Y to be the
component norms. Both ends of the comparison may move within the cube.
-/
namespace Robin.LocalPair
noncomputable section
set_option maxHeartbeats 3500000

def path (s : Bool) (x : V) : V := if s then B x else A x

theorem increments (s : Bool) {x y : V} (hx : x ∈ Cube) :
    0.2159 ≤ path s x 0 ∧ 1 ≤ path s x 1 ∧ |path s x 2| ≤ 0.09 ∧
    path s y 2 = path s x 2 ∧ |path s y 0 - path s x 0| ≤ dist y x ∧
    |path s y 1 - path s x 1| ≤ dist y x := by
  have q (i : Fin 3) := (bounds hx i).1
  unfold r at q
  have k (i : Fin 3) : |y i - x i| ≤ dist y x := by
    simpa only [Real.norm_eq_abs,dist_eq_norm,Pi.sub_apply] using norm_le_pi_norm (y-x) i
  cases s <;> norm_num [path,A,B,triple] <;>
    repeat' first | apply And.intro | linarith [q 0,q 1,q 2,k 0,k 1,k 2,dist_nonneg (x:=y) (y:=x)]

theorem entries (s : Bool) {x y : V} (hx : x ∈ Cube) :
    let U := path s x 0
    let V₀ := path s x 1
    let W := path s x 2
    let a := (path s y 0-U)/U
    let b := (path s y 1-V₀)/V₀
    |a| ≤ 4.64*dist y x ∧ |a*W/V₀| ≤ 0.418*dist y x ∧ |b| ≤ dist y x := by
  obtain ⟨u,v,w,_,p,q⟩ := increments (y:=y) s hx
  dsimp only
  have hp := dist_nonneg (x:=y) (y:=x)
  have h1 : 0 < path s x 0 := by linarith
  have h2 : 0 < path s x 1 := by linarith
  have h : |(path s y 0-path s x 0)/path s x 0| ≤ 4.64*dist y x := by
    rw [abs_div,abs_of_pos h1,div_le_iff₀ h1]
    linarith only [p,mul_le_mul_of_nonneg_left u hp,hp]
  refine ⟨h,?_,?_⟩
  · rw [abs_div,abs_mul,abs_of_pos h2,div_le_iff₀ h2]
    linarith only [mul_le_mul h w (abs_nonneg _) (by positivity),mul_le_mul_of_nonneg_left v hp,hp]
  · rw [abs_div,abs_of_pos h2,div_le_iff₀ h2]
    linarith only [q,mul_le_mul_of_nonneg_left v hp]

theorem frobenius (s : Bool) {x y : V} (hx : x ∈ Cube) (X Y : ℝ) :
    let U := path s x 0
    let V₀ := path s x 1
    let W := path s x 2
    let a := (path s y 0-U)/U
    let b := (path s y 1-V₀)/V₀
    (|a| *X)^2+(|a*W/V₀| *X+|b| *Y)^2 ≤ (4.8*dist y x)^2*(X^2+Y^2) := by
  obtain ⟨e,f,g⟩ := entries (y:=y) s hx
  intro U V₀ W a b
  have u : |a|^2+|a*W/V₀|^2+|b|^2 ≤ (4.8*dist y x)^2 := by
    unfold a b U V₀ W
    linarith only [pow_le_pow_left₀ (abs_nonneg _) e 2,pow_le_pow_left₀ (abs_nonneg _) f 2,
      pow_le_pow_left₀ (abs_nonneg _) g 2,sq_nonneg (dist y x)]
  have z := mul_le_mul_of_nonneg_right u (add_nonneg (sq_nonneg X) (sq_nonneg Y))
  linarith only [z,sq_nonneg (|a| *Y),sq_nonneg (|a*W/V₀| *Y-|b| *X)]

end
end Robin.LocalPair
#print axioms Robin.LocalPair.frobenius

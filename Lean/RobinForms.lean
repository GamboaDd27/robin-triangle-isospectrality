import MinMax
/-!
Main positive result from abstract form data. No continuity, fixed point,
spectral gap, transported error, matrix sign or eigenvalue matching assumption.
See FORMALIZATION.md for the remaining physical instantiation.
-/
namespace Robin.LocalPair
open Finset
noncomputable section
set_option maxHeartbeats 5200000

variable {H E F G : Type} [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {S : V → ℕ → ℝ} {P : V → V} {s : Bool}

-- G is the orthogonal sum of the gradient, mass and trace spaces.
-- T g is (∇g, 2g, trace g). The error vector comes from the polynomial flux.
structure Flux (M R : Form H) (T : H →ₗ[ℝ] G) (s : Bool) (i : Fin 4) where
  f : H
  m : ℝ
  size : 0.999 ≤ m
  unit : M f f = 1
  base : |R f f-center s i| ≤ 0.000000000001
  error : G
  bound : ‖error‖^2 ≤ eta i^2
  green : ∀ g, Real.sqrt m * (R f g-center s i*M f g) = inner ℝ error (T g)

def Flux.toWitness {M R : Form H} {T : H →ₗ[ℝ] G} {i : Fin 4}
    (p : Flux M R T s i) (energy : ∀ v, ‖T v‖^2 = R v v + 4*M v v) :
    Witness M R s i where
  f := p.f
  m := p.m
  size := p.size
  unit := p.unit
  base := p.base
  flux := by
    intro g
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p.error (T g)) 2
    rw [sq_abs,←p.green,mul_pow,Real.sq_sqrt (show 0 ≤ p.m by linarith [p.size]),mul_pow] at hh
    rw [← energy]
    exact hh.trans (mul_le_mul_of_nonneg_right p.bound (sq_nonneg _))

def inc (s : Bool) (du dv : ℝ) (x : V) := if s then du*x 1+dv*x 2 else du*x 0

structure Family (H E F G : Type) [AddCommGroup H] [Module ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (S : V → ℕ → ℝ) (P : V → V) (s : Bool) where
  M : Form H
  Q : V → Form H
  base : Model M (Q 0)
  symm : ∀ x ∈ Cube, Sym (Q x)
  basis : ∀ x ∈ Cube, System M (Q x) (S (P x))
  cuts : ∀ x ∈ Cube, Partition M (Q x)
  T : H →ₗ[ℝ] G
  norm : ∀ v, ‖T v‖^2 = Q 0 v v + 4*M v v
  witness : ∀ i, Flux M (Q 0) T s i
  pull : ∀ x ∈ Cube, ∀ y ∈ Cube, ∀ f, Pull E F (dist y x) (Q x f f) (Q y f f)
  du : Fin 4 → ℝ
  dv : Fin 4 → ℝ
  derivative : ∀ x, ∀ hx : x ∈ Cube, ∀ i,
    (pull 0 zero_cube x hx (witness i).f).slope = inc s (du i) (dv i) x

namespace Family
variable (a : Family H E F G S P s)

theorem moving (x : V) (hx : x ∈ Cube) : Motion (a.Q 0) (a.Q x) := by
  refine ⟨a.symm x hx,?_⟩
  intro f
  have h := Pull.change dist_nonneg (small_dist zero_cube hx) (a.pull 0 zero_cube x hx f)
  rw [dist_zero_right] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (by norm_num : (0:ℝ) ≤ 10)) (a.base.pos f))

def side (x : V) (hx : x ∈ Cube) : Side (S (P x)) s where
  mono := (a.basis x hx).ordered
  pos := eigen_nonneg a.base (a.moving x hx) (a.basis x hx)
  slices := (a.cuts x hx).slices (a.basis x hx)
  mode i := ((a.witness i).toWitness a.norm).trial a.base (a.moving x hx) (a.basis x hx)
    (inc s (a.du i) (a.dv i) x) (by
      have h := (a.pull 0 zero_cube x hx (a.witness i).f).linear dist_nonneg
        (small_dist zero_cube hx)
      rw [a.derivative,dist_zero_right] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ r from hx) 2) (by norm_num))
          (a.base.pos _)))

include a in
theorem cont : ContinuousOn (fun x => first3 S (P x)) Cube := by
  apply cont_spectrum S P a.M a.Q a.basis
  · intro x hx y hy f
    have h := Pull.change dist_nonneg (small_dist hx hy) (a.pull x hx y hy f)
    have p := a.pull x hx y hy f
    have hn : 0 ≤ a.Q x f f := by
      rw [p.source]
      exact add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => p.pos i)
    linarith only [(abs_le.mp h).2,mul_nonneg (dist_nonneg (x:=y) (y:=x)) hn]
  · intro x hx i
    have b := (abs_lt.mp ((a.side x hx).hits i.castSucc)).2
    have t : center s i.castSucc ≤ 85.9 := by
      have : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases this with rfl|rfl|rfl <;> cases s <;> norm_num [center,Fin.castSucc]
    change S (P x) i.val - center s i.castSucc < 1/100 at b
    linarith

end Family

structure Coefficients (a : Family H E F G S A false) (b : Family H E F G S B true) : Prop where
  one : ∀ i : Fin 3, |a.du i.castSucc-colA i| ≤ 0.000001
  two : ∀ i : Fin 3, |-b.du i.castSucc-colB i| ≤ 0.000001
  three : ∀ i : Fin 3, |-b.dv i.castSucc-colC i| ≤ 0.000001

def assemble (a : Family H E F G S A false) (b : Family H E F G S B true)
    (c : Coefficients a b) (x : V) (hx : x ∈ Cube) : Data (S (A x)) (S (B x)) x where
  a := a.side x hx
  b := b.side x hx
  duA i := a.du i.castSucc
  duB i := b.du i.castSucc
  dvB i := b.dv i.castSucc
  cA := c.one
  cB := c.two
  cC := c.three
  left _ := rfl
  right _ := rfl

theorem from_forms (a : Family H E F G S A false) (b : Family H E F G S B true)
    (c : Coefficients a b) :
    ∃ x ∈ Cube, Chart (A x) ∧ Chart (B x) ∧ A x 2 = 0 ∧ 0 < B x 2 ∧
      DifferentShapes (A x) (B x) ∧ B x 0 * B x 1 < A x 0 * A x 1 ∧
      first3 S (A x) = first3 S (B x) ∧ 0.048 < S (B x) 3-S (A x) 3 :=
  verified S (a.cont.sub b.cont) (assemble a b c)

theorem from_minmax (a : Family H E F G S A false) (b : Family H E F G S B true)
    (c : Coefficients a b) :
    ∃ x ∈ Cube, Chart (A x) ∧ Chart (B x) ∧ A x 2 = 0 ∧ 0 < B x 2 ∧
      DifferentShapes (A x) (B x) ∧ B x 0 * B x 1 < A x 0 * A x 1 ∧
      (∀ i : Fin 3, value a.M (a.Q x) i.val = value b.M (b.Q x) i.val) ∧
      0.048 < value b.M (b.Q x) 3 - value a.M (a.Q x) 3 := by
  obtain ⟨x,hx,p,q,m,n,shape,area,e,g⟩ := from_forms a b c
  refine ⟨x,hx,p,q,m,n,shape,area,?_,?_⟩
  · intro i
    rw [(a.basis x hx).minmax,(b.basis x hx).minmax]
    exact congrFun e i
  · rw [(a.basis x hx).minmax,(b.basis x hx).minmax]
    exact g

end
end Robin.LocalPair
#print axioms Robin.LocalPair.from_forms
#print axioms Robin.LocalPair.from_minmax

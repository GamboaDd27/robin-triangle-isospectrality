import Variational
/-!
Derive the weak test estimates for the whole form domain from control on
the diagonal and a centered flux bound. A fixed normalized trial function
is used across the cube. Indices start at zero throughout the Lean code.
-/
namespace Robin.LocalPair
open Finset
noncomputable section
set_option maxHeartbeats 4500000
variable {H : Type} [AddCommGroup H] [Module ℝ H]
variable {M Q R : Form H} {μ : ℕ → ℝ} {s : Bool} {i : Fin 4}

def Sym (T : Form H) := ∀ f g, T f g = T g f

theorem polar (T : Form H) (st : Sym T) (f g : H) (a b : ℝ) :
    T (a • f + b • g) (a • f + b • g) =
      a^2*T f f + 2*a*b*T f g + b^2*T g g := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [st g f]
  ring

theorem rescaled (R D : Form H) (sr : Sym R) (sd : Sym D) (e : ℝ) (he : 0 < e)
    (h : ∀ v, |D v v| ≤ e*R v v) (f g : H) (hf : 0 < R f f) :
    (D f g)^2 ≤ e^2*R f f*R g g := by
  have hl := (abs_le.mp (h (D f g • f + (e*R f f) • g))).2
  have hr := (abs_le.mp (h (D f g • f + (-(e*R f f)) • g))).1
  rw [polar D sd,polar R sr] at hl hr
  apply le_of_mul_le_mul_left _ (mul_pos he hf)
  linarith only [hl,hr]

structure Model (M R : Form H) : Prop where
  mass : ∀ f, 0 ≤ M f f
  symm : Sym R
  pos : ∀ f, 0 ≤ R f f

structure Motion (R Q : Form H) : Prop where
  symm : Sym Q
  change : ∀ f, |Q f f-R f f| ≤ 10*r*R f f

structure Witness (M R : Form H) (s : Bool) (i : Fin 4) where
  f : H
  m : ℝ
  size : 0.999 ≤ m
  unit : M f f = 1
  base : |R f f-center s i| ≤ 0.000000000001
  flux : ∀ g, m*(R f g-center s i*M f g)^2 ≤ eta i^2*(R g g + 4*M g g)

theorem Witness.pos (w : Witness M R s i) : 0 < R w.f w.f := by
  have he : 1 < center s i := by
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> cases s <;> norm_num [center]
  linarith [(abs_le.mp w.base).1]

theorem bilinear (base : Model M R) (mv : Motion R Q) (w : Witness M R s i) (g : H) :
    (Q w.f g - R w.f g)^2 ≤ (10*r)^2 * R w.f w.f * (R g g + 4*M g g) := by
  have sy : Sym (Q-R) := by
    intro x y
    change Q x y-R x y = Q y x-R y x
    rw [mv.symm x y,base.symm x y]
  have b : (Q w.f g - R w.f g)^2 ≤ (10*r)^2*R w.f w.f*R g g :=
    rescaled R (Q-R) base.symm sy (10*r) (by norm_num [r]) mv.change w.f g w.pos
  exact b.trans (mul_le_mul_of_nonneg_left
    (by linarith [base.mass g]) (mul_nonneg (sq_nonneg _) w.pos.le))

theorem test_coeff (b : System M Q μ) (n : ℕ) (c : ℕ → ℝ) (f : H) (E : ℝ) :
    let g := b.vec (fun j : Fin n => c j.val)
    Q g g + 4*M g g = ∑ j ∈ range n, (μ j+4)*(c j)^2 ∧
    Q f g - E*M f g = ∑ j ∈ range n, (μ j-E)*M f (b.φ j)*c j := by
  dsimp only
  constructor
  · rw [b.energy_vec,b.mass_vec,mul_sum,←sum_add_distrib,←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => (add_mul _ _ _).symm
  · rw [b.residual_vec,←Fin.sum_univ_eq_sum_range]

def Witness.trial (w : Witness M R s i) (base : Model M R) (mv : Motion R Q)
    (b : System M Q μ) (ell : ℝ)
    (linear : |Q w.f w.f-R w.f w.f-ell| ≤ 100*r^2*R w.f w.f) : Trial μ s i where
  z j := M w.f (b.φ j)
  m := w.m
  p := R w.f w.f
  q := Q w.f w.f
  ell := ell
  mass := by simpa only [w.unit] using b.mass w.f
  energy := b.energy w.f
  size := w.size
  base := w.base
  change := mv.change w.f
  linear := linear
  test := by
    intro n c
    let g := b.vec (fun j : Fin n => c j.val)
    obtain ⟨eq,ev⟩ := test_coeff b n c w.f (center s i)
    refine ⟨R g g+4*M g g,R w.f g-center s i*M w.f g,Q w.f g-R w.f g,
      by linarith [base.pos g,base.mass g],w.flux g,bilinear base mv w g,?_,?_⟩
    · rw [← eq]
      change (1-10*r)*(R g g+4*M g g) ≤ Q g g+4*M g g
      linarith only [(abs_le.mp (mv.change g)).1,mul_nonneg rpos.le (base.mass g)]
    · rw [← ev]
      change Q w.f g-center s i*M w.f g = _
      ring

theorem eigen_nonneg (base : Model M R) (mv : Motion R Q) (b : System M Q μ)
    (j : ℕ) : 0 < μ j+4 := by
  have h := (abs_le.mp (mv.change (b.φ j))).1
  rw [b.weak,b.ortho,ite_eq_left rfl] at h
  unfold r at h
  linarith [base.pos (b.φ j)]

end
end Robin.LocalPair
#print axioms Robin.LocalPair.Witness.trial

import Energy
import Mathlib.Tactic.LinearCombination
/-! Density extends the reference identities to arbitrary Sobolev tests.
Pair the resulting residual with the six components of the energy graph. -/
namespace Robin.Tri
open Robin.LocalPair Robin.Poly
noncomputable section
set_option maxHeartbeats 5000000
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
namespace Domain
variable (d : Domain H Z)
theorem extend (F : H → ℝ) (c : Continuous F)
    (a : ∀ x y, F (x+y) = F x + F y) (b : ∀ (r : ℝ) x, F (r • x) = r * F x)
    (h : ∀ p, F (d.val p) = 0) (f : H) : F f = 0 := by
  have z : Submodule.span ℝ (Set.range d.val) ≤
      LinearMap.ker (⟨⟨F,a⟩,b⟩ : H →ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact h p
  have hz : (Submodule.span ℝ (Set.range d.val) : Set H) ⊆ {x | F x = 0} := fun _ hx => z hx
  exact closure_minimal hz (isClosed_eq c continuous_const) (d.dense f)

theorem parts_s (a : P) (f : H) :
    inner ℝ (d.s (d.val a)) (d.m f) + inner ℝ (d.m (d.val a)) (d.s f) =
    inner ℝ (d.tr 1 (d.val a)) (d.tr 1 f) - inner ℝ (d.tr 2 (d.val a)) (d.tr 2 f) := by
  apply sub_eq_zero.mp
  refine d.extend (fun g => inner ℝ (d.s (d.val a)) (d.m g) + inner ℝ (d.m (d.val a)) (d.s g) -
    (inner ℝ (d.tr 1 (d.val a)) (d.tr 1 g) - inner ℝ (d.tr 2 (d.val a)) (d.tr 2 g))) ?_ ?_ ?_ ?_ f
  · fun_prop
  · intros; simp only [map_add,inner_add_right]; ring
  · intros; simp only [map_smul,real_inner_smul_right]; ring
  · intro p
    simp only [d.der_s,d.vol,d.side]
    exact sub_eq_zero.mpr (green_s a p)

theorem parts_t (a : P) (f : H) :
    inner ℝ (d.t (d.val a)) (d.m f) + inner ℝ (d.m (d.val a)) (d.t f) =
    inner ℝ (d.tr 1 (d.val a)) (d.tr 1 f) - inner ℝ (d.tr 0 (d.val a)) (d.tr 0 f) := by
  apply sub_eq_zero.mp
  refine d.extend (fun g => inner ℝ (d.t (d.val a)) (d.m g) + inner ℝ (d.m (d.val a)) (d.t g) -
    (inner ℝ (d.tr 1 (d.val a)) (d.tr 1 g) - inner ℝ (d.tr 0 (d.val a)) (d.tr 0 g))) ?_ ?_ ?_ ?_ f
  · fun_prop
  · intros; simp only [map_add,inner_add_right]; ring
  · intros; simp only [map_smul,real_inner_smul_right]; ring
  · intro p
    simp only [d.der_t,d.vol,d.side]
    exact sub_eq_zero.mpr (green_t a p)

def divergence (p : V) (a b : P) :=
  gx p (d.s (d.val a)) + gy p (d.s (d.val b)) (d.t (d.val b))

def flux (p : V) (i : Fin 3) (a b : P) :=
  gx p (rs i) • d.tr i (d.val a) + gy p (rs i) (rt i) • d.tr i (d.val b)

theorem gauss (p : V) (a b : P) (f : H) :
    inner ℝ (d.divergence p a b) (d.m f) +
    inner ℝ (d.m (d.val a)) (gx p (d.s f)) +
    inner ℝ (d.m (d.val b)) (gy p (d.s f) (d.t f)) =
    ∑ i : Fin 3, inner ℝ (d.flux p i a b) (d.tr i f) := by
  simp only [divergence,flux,Fin.sum_univ_three,gx,gy,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
  simp [rs,rt]
  linear_combination (1/p 0) * (d.parts_s a f) + (-p 2/jac p) * (d.parts_s b f) +
    (1/p 1) * (d.parts_t b f)

def wall (p : V) (i : Fin 3) (u a b : P) :=
  Real.sqrt (ρ p i) • d.tr i (d.val u) + (Real.sqrt (ρ p i))⁻¹ • d.flux p i a b

def err (p : V) (E : ℝ) (u a b : P) :=
  six (gx p (d.s (d.val u)) - d.m (d.val a))
    (gy p (d.s (d.val u)) (d.t (d.val u)) - d.m (d.val b))
    ((-(1/2):ℝ) • (d.divergence p a b + E • d.m (d.val u)))
    (d.wall p 0 u a b) (d.wall p 1 u a b) (d.wall p 2 u a b)

theorem green {p : V} (hp : Chart p) (E : ℝ) (u a b : P) (f : H) :
    d.ref.q 1 p (d.val u) f - E*d.ref.M (d.val u) f =
    inner ℝ (d.err p E u a b) (d.graph p f) := by
  have h (i : Fin 3) : inner ℝ (d.wall p i u a b) (Real.sqrt (ρ p i) • d.tr i f) =
      ρ p i * inner ℝ (d.tr i (d.val u)) (d.tr i f) +
      inner ℝ (d.flux p i a b) (d.tr i f) := by
    have t := rho_pos hp i
    rw [wall,inner_add_left,real_inner_smul_right,real_inner_smul_left,←mul_assoc,
      Real.mul_self_sqrt t.le,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr t).ne',one_mul]
  have e := d.gauss p a b f
  rw [Fin.sum_univ_three] at e
  rw [form,grad,grad,two_inner,Fin.sum_univ_three,err,graph_apply,six_inner,h,h,h]
  simp only [inner_sub_left,real_inner_smul_left,real_inner_smul_right,inner_add_left]
  rw [show d.ref.M (d.val u) f = inner ℝ (d.m (d.val u)) (d.m f) from rfl]
  linarith only [e]

end Domain
end
end Robin.Tri
#print axioms Robin.Tri.Domain.green

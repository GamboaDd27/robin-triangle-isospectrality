import Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
/-! The same two-component pullback acts on gradients and on edge conormals. -/
namespace Robin.Tri
open Robin.LocalPair
noncomputable section
set_option maxHeartbeats 4000000

abbrev Vec (n : ℕ) (Z : Type) := PiLp 2 (fun _ : Fin n => Z)
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def two (a b : Z) : Vec 2 Z := WithLp.toLp 2 ![a,b]
omit [InnerProductSpace ℝ Z] in
theorem two_sq (a b : Z) : ‖two a b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  rfl
theorem two_inner (a b c d : Z) :
    inner ℝ (two a b) (two c d) = inner ℝ a c + inner ℝ b d := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  rfl

def jac (p : V) := p 0 * p 1
def gx (p : V) (a : Z) := (1/p 0) • a
def gy (p : V) (a b : Z) := (-(p 2)/jac p) • a + (1/p 1) • b
def grad (p : V) (a b : Z) := two (gx p a) (gy p a b)
theorem grad_hom (p : V) (a b : Z) (k : ℝ) :
    grad p (k • a) (k • b) = k • grad p a b := by
  ext i
  fin_cases i <;> simp [grad,two,gx,gy,smul_smul,smul_add,mul_comm]

theorem grad_scale (p : V) (a b : Z) (k : ℝ) (hk : 0 < k) :
    grad (k • p) a b = k⁻¹ • grad p a b := by
  have e : -(k*p 2)/(k*p 0*(k*p 1)) = k⁻¹ * (-p 2 / (p 0*p 1)) := by
    rw [show k*p 0*(k*p 1)=k*k*(p 0*p 1) by ring,neg_mul_eq_mul_neg,
      div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
    field_simp
  ext i
  fin_cases i <;> simp [grad,two,gx,gy,jac,smul_smul,smul_add,smul_eq_mul,
    mul_comm, mul_left_comm,mul_assoc]; rw [← mul_assoc k k, mul_mul_mul_comm k k (p 0) (p 1),e]
  
def changeMap (p q : V) : Vec 2 Z →ₗ[ℝ] Vec 2 Z :=
  let a := (q 0 - p 0)/p 0
  let b := (q 1 - p 1)/p 1
  let m := -(a*p 2/p 1)
  { toFun := fun x => two (a • x 0) (m • x 0 + b • x 1)
    map_add' := by
      intro f g
      ext i
      fin_cases i <;> simp [two,smul_add]; abel
    map_smul' := by
      intro k f
      ext i
      fin_cases i <;> simp [two,smul_add,smul_smul,mul_comm] }

theorem change_bound (s : Bool) {x y : V} (hx : x ∈ Cube) (u : Vec 2 Z) :
    ‖changeMap (path s x) (path s y) u‖ ≤ 4.8*dist y x*‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2 _ u,Fin.sum_univ_two]
  refine le_trans ?_ (frobenius (y:=y) s hx ‖u 0‖ ‖u 1‖)
  simp only [changeMap,LinearMap.coe_mk,AddHom.coe_mk,two_sq,norm_smul,Real.norm_eq_abs]
  apply add_le_add le_rfl
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_add_le _ _).trans (by simp only [norm_smul,Real.norm_eq_abs,abs_neg];exact le_rfl)

theorem invert {p q : V} (hp : Chart p) (hq : Chart q) (hw : q 2 = p 2) (a b : Z) :
    grad q a b + changeMap p q (grad q a b) = grad p a b := by
  have h₁ := hp.1
  have h₂ := hp.2.1
  have h₃ := hq.1
  have h₄ := hq.2.1
  ext i
  fin_cases i <;> simp [changeMap,grad,gx,gy,jac,two,hw] <;> match_scalars <;> field_simp <;> ring

theorem path_chart (s : Bool) {x : V} (hx : x ∈ Cube) : Chart (path s x) := by
  obtain ⟨a,b,_⟩ := geometry hx
  cases s
  · exact a
  · exact b

def transport (s : Bool) {x y : V} (hx : x ∈ Cube) (hy : y ∈ Cube) (a b : Z) :
    Transform (Vec 2 Z) (dist y x) where
  z := grad (path s x) a b
  y := grad (path s y) a b
  C := changeMap (path s x) (path s y)
  op := change_bound s hx
  equation := invert (path_chart s hx) (path_chart s hy)
    (increments (y:=y) s hx).2.2.2.1 a b

end
end Robin.Tri
#print axioms Robin.Tri.transport

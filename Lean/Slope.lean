import Moving
import Bulk
/-! Identify both columns of the shape variation before normalizing a test polynomial. -/
namespace Robin.Tri
open Robin.LocalPair Robin.Poly
noncomputable section
set_option maxHeartbeats 5000000
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
open Robin.LocalPair.Numeric

def lin (p q : V) (u v : ℝ) := (q 0-p 0)*u+(q 1-p 1)*v
def action (p q : V) (z : Vec 2 Z) := inner ℝ z (changeMap p q z)

theorem action_mul (p q : V) (z : Vec 2 Z) (c : ℝ) :
    action p q (c • z) = c^2*action p q z := by
  rw [action,map_smul,real_inner_smul_left,real_inner_smul_right,action,sq,mul_assoc]

theorem act (p q : V) (a b : Z) :
    action p q (two a b) =
    lin p q ((inner ℝ a a - p 2 * inner ℝ a b / p 1) / p 0) (inner ℝ b b / p 1) := by
  change inner ℝ (two a b) (two (((q 0-p 0)/p 0) • a)
    ((-((q 0-p 0)/p 0*p 2/p 1)) • a + ((q 1-p 1)/p 1) • b)) = _
  rw [two_inner,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm a b,lin]
  ring

namespace Domain
variable (d : Domain H Z)
theorem bulk_lin (p q : V) (E : ℝ) (u a b : P) (c : ℝ) :
    jac p * (2 * action p q (grad p (d.s (c • d.val u)) (d.t (c • d.val u)))) =
    c^2 * lin p q (bulkV p E u a b).u (bulkV p E u a b).v := by
  rw [map_smul,map_smul,grad_hom,action_mul,grad,act]
  simp only [gx,gy,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (d.s (d.val u)) (d.t (d.val u))]
  simp only [d.der_s,d.der_t,d.vol,bulkV,assembleRecord,volume,jac,lin]
  ring

theorem edge_lin {p : V} (hp : Chart p) (q : V) (i : Fin 3) (u a b : P) (c : ℝ) :
    jac p * (action p q ((ρ p i)⁻¹ • normal p i) * (ρ p i * ‖d.tr i (c • d.val u)‖^2)) =
    c^2 * lin p q (edgeV p i u a b).u (edgeV p i u a b).v := by
  have j := jp hp
  have r := rho_pos hp i
  rw [action_mul,normal,grad,act,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    ←real_inner_self_eq_norm_sq,d.side]
  simp only [edgeV,edgeTerms,Edge.val,trace,facN,hN,kN,lin,Real.inner_apply]
  field_simp

theorem slope (s : Bool) {x y : V} (hx : x ∈ Cube) (hy : y ∈ Cube) (E : ℝ)
    (u a b : P) (c : ℝ) :
    let p := path s x
    let q := path s y
    jac p * (d.moving s hx hy (c • d.val u)).slope =
      -(c^2 * lin p q (totalV p E u a b).u (totalV p E u a b).v) := by
  intro p q
  let w := d.moving s hx hy (c • d.val u)
  have e (i : Fin 3) : jac p * w.edgeLin i =
      c^2 * lin p q (edgeV p i u a b).u (edgeV p i u a b).v :=
    d.edge_lin (path_chart s hx) q i u a b c
  have k : jac p * (2 * inner ℝ w.bulk.z (w.bulk.C w.bulk.z)) =
      c^2 * lin p q (bulkV p E u a b).u (bulkV p E u a b).v := d.bulk_lin p q E u a b c
  change jac p * w.slope = _
  rw [Pull.slope,Fin.sum_univ_three,mul_neg,mul_add,k,mul_add,mul_add,e,e,e]
  simp only [totalV,Four.add,lin]
  ring

end Domain
end
end Robin.Tri
#print axioms Robin.Tri.Domain.slope

import WeakGreen
import Integrals
/-! Identify the length factors and weighted trace contributions exactly. -/
namespace Robin.Tri
open Robin.LocalPair Robin.Poly
noncomputable section
set_option maxHeartbeats 5000000
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
open Robin.LocalPair.Numeric
def hN (p : V) (i : Fin 3) : ℝ := jac p * gx p (rs i)
def kN (p : V) (i : Fin 3) : ℝ := jac p * gy p (rs i) (rt i)
def facN (p : V) (i : Fin 3) : Factor := ⟨jac p * ρ p i,(jac p * ρ p i)⁻¹⟩

theorem jp {p : V} (hp : Chart p) : 0 < jac p := mul_pos hp.1 hp.2.1

theorem normals {p : V} (hp : Chart p) :
    hN p 0 = 0 ∧ kN p 0 = -p 0 ∧ hN p 1 = p 1 ∧ kN p 1 = p 0 - p 2 ∧
    hN p 2 = -p 1 ∧ kN p 2 = p 2 := by
  have := hp.1
  have := hp.2.1
  simp [hN,kN,gx,gy,jac,rs,rt]
  repeat' first | apply And.intro | (solve | field_simp | field_simp; ring)

theorem fac_formula {p : V} (hp : Chart p) (i : Fin 3) :
    facN p i = len ((hN p i)^2+(kN p i)^2) := by
  have h : (hN p i)^2+(kN p i)^2 = (jac p * ρ p i)^2 := by
    simp only [hN,kN,mul_pow,ρ,normal,grad,two_sq,Real.norm_eq_abs,sq_abs,mul_add]
  rw [h,len,Real.sqrt_sq (mul_nonneg (jp hp).le (rho_pos hp i).le)]
  rfl

def edgeV (p : V) (i : Fin 3) (u a b : P) :=
  (edgeTerms (p 0) (p 1) (p 2) (hN p i) (kN p i)
    (trace (region i) u a b)).val (facN p i)
def mixedV (p : V) (i : Fin 3) (u a b : P) :=
  cross (hN p i) (kN p i) (trace (region i) u a b)
def bulkV (p : V) (E : ℝ) (u a b : P) :=
  (assembleRecord (p 0) (p 1) (p 2) E (volume u a b)
    (trace .bottom u a b) (trace .diagonal u a b) (trace .left u a b)).bulk
def totalV (p : V) (E : ℝ) (u a b : P) :=
  (((bulkV p E u a b).add (edgeV p 0 u a b)).add (edgeV p 1 u a b)).add (edgeV p 2 u a b)

theorem total_eq (s : Bool) (i : Fin 4) (u a b : P) :
    totalV (path s 0) (center s i) u a b = (integralRecord s i u a b).val (lengths s) := by
  have hp := path_chart s zero_cube
  obtain ⟨h,k,l,m,n,r⟩ := normals hp
  simp only [totalV,edgeV,fac_formula hp,h,k,l,m,n,r,zero_pow (by decide : 2 ≠ 0),
    zero_add,neg_sq,add_comm ((path s 0 1)^2) ((path s 0 0-path s 0 2)^2),
    add_comm ((path s 0 1)^2) ((path s 0 2)^2)]
  rfl

theorem dot3 (x y z : Z) (a b c : ℝ) :
    ‖a • x + (b • y + c • z)‖^2 =
    a^2 * inner ℝ x x + b^2 * inner ℝ y y + c^2 * inner ℝ z z +
    2*(a*b*inner ℝ x y + a*c*inner ℝ x z + b*c*inner ℝ y z) := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm x y,real_inner_comm x z,real_inner_comm y z]
  ring

namespace Domain
variable (d : Domain H Z)
theorem wall_sq {p : V} (hp : Chart p) (i : Fin 3) (u a b : P) :
    jac p * ‖d.wall p i u a b‖^2 = (edgeV p i u a b).err + 2*mixedV p i u a b := by
  have r := rho_pos hp i
  have j := jp hp
  have z := Real.sqrt_pos.mpr r
  rw [wall,flux,smul_add,smul_smul,smul_smul,dot3]
  simp only [d.side,edgeV,edgeTerms,Edge.val,mixedV,cross,trace,facN,hN,kN]
  rw [←Real.sq_sqrt r.le]
  rw [Real.sqrt_sq z.le]
  field_simp
  ring

theorem wall_q (p : V) (i : Fin 3) (u a b : P) :
    jac p * (ρ p i * ‖d.tr i (d.val u)‖^2) = (edgeV p i u a b).q := by
  rw [←real_inner_self_eq_norm_sq,d.side]
  simp only [edgeV,edgeTerms,Edge.val,trace,facN]
  ring

end Domain
end
end Robin.Tri
#print axioms Robin.Tri.Domain.wall_sq

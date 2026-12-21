import Wall
/-! Interior energy and the three squared residual terms in physical units. -/
namespace Robin.Tri
open Robin.LocalPair Robin.Poly
noncomputable section
set_option maxHeartbeats 5000000
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
open Robin.LocalPair.Numeric

namespace Domain
variable (d : Domain H Z)
theorem bulk_q (p : V) (E : ℝ) (u a b : P) :
    jac p * ‖grad p (d.s (d.val u)) (d.t (d.val u))‖^2 = (bulkV p E u a b).q := by
  rw [grad,two_sq,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
  simp only [gx,gy,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (d.s (d.val u)) (d.t (d.val u))]
  simp only [d.der_s,d.der_t,d.vol,bulkV,assembleRecord,volume,jac]
  ring

theorem quotient (p : V) (E : ℝ) (u a b : P) :
    jac p * d.ref.q 1 p (d.val u) (d.val u) = (totalV p E u a b).q := by
  rw [diag,Fin.sum_univ_three,mul_add,bulk_q d p E u a b,mul_add,mul_add,
    wall_q d p 0 u a b,wall_q d p 1 u a b,wall_q d p 2 u a b]
  simp only [totalV,Four.add]
  ring

theorem bulk_err {p : V} (hp : Chart p) (E : ℝ) (u a b : P) :
    jac p * (‖gx p (d.s (d.val u)) - d.m (d.val a)‖^2 +
      ‖gy p (d.s (d.val u)) (d.t (d.val u)) - d.m (d.val b)‖^2 +
      ‖(-(1/2):ℝ) • (d.divergence p a b + E • d.m (d.val u))‖^2) +
      2*(mixedV p 0 u a b + mixedV p 1 u a b + mixedV p 2 u a b) =
      (bulkV p E u a b).err := by
  obtain ⟨h,k,l,m,n,r⟩ := normals hp
  simp only [mixedV,h,k,l,m,n,r]
  simp only [←real_inner_self_eq_norm_sq,divergence,gx,gy,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (d.s (d.val u)) (d.t (d.val u)),
      real_inner_comm (d.s (d.val u)) (d.m (d.val a)),
      real_inner_comm (d.s (d.val u)) (d.m (d.val b)),
      real_inner_comm (d.t (d.val u)) (d.m (d.val b)),
      real_inner_comm (d.s (d.val a)) (d.s (d.val b)),
      real_inner_comm (d.s (d.val a)) (d.t (d.val b)),
      real_inner_comm (d.s (d.val b)) (d.t (d.val b)),
      real_inner_comm (d.m (d.val u)) (d.s (d.val a)),
      real_inner_comm (d.m (d.val u)) (d.s (d.val b)),
      real_inner_comm (d.m (d.val u)) (d.t (d.val b))]
  simp only [d.der_s,d.der_t,d.vol,bulkV,assembleRecord,volume,jac,
    show region 0 = .bottom from rfl,show region 1 = .diagonal from rfl,show region 2 = .left from rfl]
  ring

theorem residual {p : V} (hp : Chart p) (E : ℝ) (u a b : P) :
    jac p * ‖d.err p E u a b‖^2 = (totalV p E u a b).err := by
  rw [err,six_sq,mul_add,mul_add,mul_add,d.wall_sq hp,d.wall_sq hp,d.wall_sq hp]
  simp only [totalV,Four.add]
  linarith only [d.bulk_err hp E u a b]

end Domain
end
end Robin.Tri
#print axioms Robin.Tri.Domain.quotient
#print axioms Robin.Tri.Domain.residual

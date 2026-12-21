import Witnesses
import Slope
/-! Combine the integral theorems with the spectral, residual and deformation
arguments. No numerical record or spectral property is a field of Domain. -/
namespace Robin.Tri
open Robin.LocalPair Robin.Poly
noncomputable section
set_option maxHeartbeats 5000000
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
open Robin.LocalPair.Numeric
namespace Domain
variable (d : Domain H Z)
def baseP (s : Bool) := path s 0
theorem base_chart (s : Bool) : Chart (baseP s) := path_chart s zero_cube
def factor (s : Bool) (i : Fin 4) :=
  Real.sqrt (jac (baseP s))/Real.sqrt (record s i).m
theorem mv (s : Bool) (i : Fin 4) :
    totalV (baseP s) (center s i) (raw s i).p (raw s i).a (raw s i).b = moments s i := by
  rw [baseP,total_eq]
  exact congrArg (fun u : Record => u.val (lengths s)) (all136 s i)

theorem mass (s : Bool) (i : Fin 4) :
    jac (baseP s) * d.ref.M (d.val (raw s i).p) (d.val (raw s i).p) = (record s i).m := by
  let w := (raw s i).p
  change jac (baseP s) * inner ℝ (d.m (d.val w)) (d.m (d.val w)) = _
  rw [d.vol]
  exact congrArg Record.m (all136 s i)

theorem mass_pos (s : Bool) (i : Fin 4) : 0 < (record s i).m := by
  obtain ⟨_,_,h⟩ := Numeric.valid s i
  linarith [h.size]

theorem factor_sq (s : Bool) (i : Fin 4) :
    factor s i ^ 2 = jac (baseP s) / (record s i).m := by
  rw [factor,div_pow,Real.sq_sqrt (jp (base_chart s)).le,Real.sq_sqrt (mass_pos s i).le]

def evaluation (s : Bool) (i : Fin 4) :
    Eval d.ref s (d.graph (baseP s)).toLinearMap i where
  f := factor s i • d.val (raw s i).p
  error := Real.sqrt (jac (baseP s)) •
    d.err (baseP s) (center s i) (raw s i).p (raw s i).a (raw s i).b
  unit := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,←mul_assoc,←sq,factor_sq]
    rw [div_mul_eq_mul_div,d.mass,div_self (mass_pos s i).ne']
  quotient := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,←mul_assoc,←sq,factor_sq]
    rw [div_mul_eq_mul_div]
    have h := d.quotient (baseP s) (center s i) (raw s i).p (raw s i).a (raw s i).b
    rw [mv] at h
    exact congrArg (· / (record s i).m) h
  residual := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (jp (base_chart s)).le]
    rw [d.residual (base_chart s)]
    exact congrArg Four.err (mv s i)
  green := by
    intro g
    have h := d.green (path_chart s zero_cube) (center s i) (raw s i).p (raw s i).a (raw s i).b g
    rw [real_inner_smul_left]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [mul_left_comm (center s i),←mul_sub,←mul_assoc,factor,mul_div_cancel₀ _
      (Real.sqrt_pos.mpr (mass_pos s i)).ne']
    exact congrArg (Real.sqrt (jac (baseP s)) * ·) h

theorem fitted (s : Bool) {x : V} (hx : x ∈ Cube) (i : Fin 4) :
    (d.moving s zero_cube hx (d.evaluation s i).f).slope = inc s (dU s i) (dV s i) x := by
  have h := d.slope s zero_cube hx (center s i)
    (raw s i).p (raw s i).a (raw s i).b (factor s i)
  dsimp only at h
  have he := mv s i
  unfold baseP at he
  rw [he,factor_sq] at h
  apply mul_left_cancel₀ (jp (path_chart s zero_cube)).ne'
  refine h.trans ?_
  cases s <;> norm_num [dU,dV,lin,inc,path,baseP,A,B,triple] <;> ring

def realize [CompleteSpace H] [CompleteSpace Z] (s : Bool)
    (cuts : ∀ x ∈ Cube, Partition d.ref.M (q d.ref s x)) :
    Realization (Vec 2 Z) (Vec 2 ℝ) (Vec 6 Z) d.ref s where
  base := d.model _
  symm _ _ := d.symmetric _
  spectral _ hx := d.spectral (path_chart s hx)
  cuts := cuts
  T := (d.graph (baseP s)).toLinearMap
  norm := d.graph_sq _
  eval := d.evaluation s
  pull _ hx _ hy := d.moving s hx hy
  slope _ hx := d.fitted s hx

theorem localized [CompleteSpace H] [CompleteSpace Z]
    (cuts : ∀ s x, x ∈ Cube → Partition d.ref.M (q d.ref s x)) :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let P := α⁻¹ • A x
      let R := α⁻¹ • B x
      Chart P ∧ Chart R ∧ P 2 = 0 ∧ 0 < R 2 ∧ DifferentShapes P R ∧
      R 0 * R 1 < P 0 * P 1 ∧
      (∀ i : Fin 3, d.ref.eigen α P i.val = d.ref.eigen α R i.val) ∧
      0.04828627 * α^2 < d.ref.eigen α R 3 - d.ref.eigen α P 3 :=
  Numeric.localized_positive (d.realize false (cuts false)) (d.realize true (cuts true))

end Domain
end
end Robin.Tri
#print axioms Robin.Tri.Domain.evaluation
#print axioms Robin.Tri.Domain.fitted
#print axioms Robin.Tri.Domain.localized

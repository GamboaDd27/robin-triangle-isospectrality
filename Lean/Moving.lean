import Domain
/-! The full pullback, including all three boundary terms. -/
namespace Robin.Tri
open Robin.LocalPair Robin.Poly
noncomputable section
set_option maxHeartbeats 5000000
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def sideMap (s : Bool) {x y : V} (hx : x ∈ Cube) (hy : y ∈ Cube) (i : Fin 3) :
    Transform (Vec 2 ℝ) (dist y x) where
  z := (ρ (path s x) i)⁻¹ • normal (path s x) i
  y := (ρ (path s x) i)⁻¹ • normal (path s y) i
  C := changeMap (path s x) (path s y)
  op := change_bound s hx
  equation := by
    rw [map_smul,←smul_add]
    exact congrArg (_ • ·) (transport s hx hy (rs i) (rt i)).equation

namespace Domain
variable (d : Domain H Z)

def moving (s : Bool) {x y : V} (hx : x ∈ Cube) (hy : y ∈ Cube) (f : H) :
    Pull (Vec 2 Z) (Vec 2 ℝ) (dist y x)
      (d.ref.q 1 (path s x) f f) (d.ref.q 1 (path s y) f f) where
  bulk := transport s hx hy (d.s f) (d.t f)
  side := sideMap s hx hy
  weight i := ρ (path s x) i * ‖d.tr i f‖^2
  pos i := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  unit i := by
    have h := rho_pos (path_chart s hx) i
    change ‖(ρ (path s x) i)⁻¹ • normal (path s x) i‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
    exact inv_mul_cancel₀ h.ne'
  source := d.diag _ _
  target := by
    rw [diag]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have h := rho_pos (path_chart s hx) i
    simp only [sideMap,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
    unfold ρ at *
    field_simp
end Domain
end
end Robin.Tri
#print axioms Robin.Tri.Domain.moving

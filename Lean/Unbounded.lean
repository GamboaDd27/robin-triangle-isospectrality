import GraphSpace
import Powers
/-! A finite-dimensional domain with injective mass would bound trace by mass. -/
namespace Robin.Simplex
open Robin.Poly
noncomputable section
set_option maxHeartbeats 1200000

theorem edge_dominates (C : ℝ) : ∃ n : ℕ,
    C * ‖put .bulk (xp n)‖ < ‖put .bottom (xp n)‖ := by
  obtain ⟨n,h⟩ := exists_nat_gt (C^2)
  refine ⟨n,?_⟩
  by_contra! he
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).not_gt
  rw [mul_pow,power_mass,power_edge,←mul_div_assoc,mul_one]
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (C^2)]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem bound {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ H]
    (J B : H →L[ℝ] Y) (hi : Function.Injective J) :
    ∃ C : ℝ, ∀ x, ‖B x‖ ≤ C * ‖J x‖ := by
  let e := LinearEquiv.ofInjective J.toLinearMap hi
  have : FiniteDimensional ℝ (LinearMap.range J.toLinearMap) := e.finiteDimensional
  let L := B.comp (LinearMap.toContinuousLinearMap e.symm.toLinearMap)
  exact ⟨‖L‖,fun x => by
    have h := L.le_opNorm (e x)
    change ‖B (e.symm (e x))‖ ≤ ‖L‖ * ‖J x‖ at h
    rwa [e.symm_apply_apply] at h⟩

theorem dim (hi : Function.Injective (proj 0)) : ¬ FiniteDimensional ℝ Space := by
  intro h
  obtain ⟨C,hc⟩ := bound (proj 0) (edge 0) hi
  obtain ⟨n,hn⟩ := edge_dominates C
  exact hn.not_ge (hc (embed (xp n)))
end
end Robin.Simplex
#print axioms Robin.Simplex.dim

import CompactSystem
/-! Realize the shifted Hilbert space as a closed range. Only finite-dimensional
approximations of the reference mass inclusion are needed for compactness. -/
namespace Robin.Compact
open Robin.LocalPair
noncomputable section
set_option maxHeartbeats 3000000

variable {H G Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {M Q : Form H}

def Approx (J : H →L[ℝ] Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (a : H →L[ℝ] (Fin n → ℝ)) (b : (Fin n → ℝ) →L[ℝ] Z),
    ∀ f, ‖J f - b (a f)‖ ≤ ε*‖f‖

omit [CompleteSpace H] in
theorem Approx.compact {J : H →L[ℝ] Z} (h : Approx J) : IsCompactOperator J := by
  have closed : IsClosed {u : H →L[ℝ] Z | IsCompactOperator u} :=
    isClosed_setOfPred_isCompactOperator
  apply closed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨n,a,b,hb⟩ := h (ε/2) (by linarith)
  refine ⟨b.comp a,(isCompactOperator_of_locallyCompactSpace_dom a).clm_comp b,?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le hb) (by linarith)

theorem fromGraph (J : H →L[ℝ] Z) (T : H →L[ℝ] G)
    (hd : ¬FiniteDimensional ℝ H) (app : Approx J) (hi : Function.Injective J)
    (hm : ∀ f g, inner ℝ (J f) (J g) = M f g)
    (hq : ∀ f g, inner ℝ (T f) (T g) = Q f g + 4*M f g)
    (k : ℝ) (hk : 0 ≤ k) (lo : ∀ f, ‖f‖ ≤ k*‖T f‖) :
    ∃ μ, Nonempty (System M Q μ) := by
  have anti := T.antilipschitz_of_bound (K := ⟨k,hk⟩) lo
  let X := LinearMap.range T.toLinearMap
  have cl : IsClosed (X : Set G) := anti.isClosed_range T.uniformContinuous
  have cc : CompleteSpace X := cl.completeSpace_coe
  let e : H ≃ₗ[ℝ] X := LinearEquiv.ofInjective T.toLinearMap anti.injective
  let u : X →L[ℝ] H := e.symm.toLinearMap.mkContinuous k (by
    intro x
    have h := lo (e.symm x)
    change ‖e.symm x‖ ≤ k * ‖e (e.symm x)‖ at h
    rw [e.apply_symm_apply] at h
    exact h)
  have hu (x : H) : u (e x) = x := e.symm_apply_apply x
  have hi' : Function.Injective (J.comp u) := hi.comp e.symm.injective
  have hd' : ¬FiniteDimensional ℝ X := fun _ => hd e.symm.finiteDimensional
  refine ofEmbedding e (J.comp u) hd' (app.compact.comp_clm u) hi' ?_ hq
  intro f g
  simp only [ContinuousLinearMap.comp_apply,hu,hm]
end
end Robin.Compact
#print axioms Robin.Compact.fromGraph

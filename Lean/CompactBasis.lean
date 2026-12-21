import Ordering
/-! Sorted Hilbert basis of a strictly positive compact symmetric operator. -/
namespace Robin.Compact
open Module Module.End
noncomputable section
set_option maxHeartbeats 3000000

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
theorem sorted_basis {T : X →L[ℝ] X} (hc : IsCompactOperator T)
    (hs : (T : Module.End ℝ X).IsSymmetric)
    (hp : ∀ v : X, v ≠ 0 → 0 < inner ℝ (T v) v)
    (hd : ¬FiniteDimensional ℝ X) :
    ∃ (b : HilbertBasis ℕ ℝ X) (t : ℕ → ℝ),
      (∀ i, 0 < t i) ∧ Antitone t ∧ ∀ i, T (b i) = t i • b i := by
  classical
  let U := (T : Module.End ℝ X)
  let F (μ : ℝ) := eigenspace U μ
  have fd (μ : ℝ) : FiniteDimensional ℝ (F μ) := by
    by_cases hz : μ = 0
    · subst μ
      have eq : F 0 = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        change x = 0
        by_contra ne
        have he : T x = (0:ℝ) • x := mem_eigenspace_iff.mp hx
        have := hp x ne
        simp [he] at this
      rw [eq]
      infer_instance
    exact ContinuousLinearMap.finite_dimensional_eigenspace hc μ hz
  let I (μ : ℝ) := Fin (finrank ℝ (F μ))
  let ι := Σ μ : ℝ, I μ
  let b (μ : ℝ) := stdOrthonormalBasis ℝ (F μ)
  let v (i : ι) : X := b i.1 i.2
  have orth : Orthonormal ℝ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun μ => ⇑(b μ)) fun μ => (b μ).orthonormal
  have sp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    have hr : (⨆ μ : ℝ, F μ) ≤ Submodule.span ℝ (Set.range v) := by
      apply iSup_le
      intro μ x hx
      let y : F μ := ⟨x,hx⟩
      have eq := congrArg (F μ).subtype ((b μ).sum_repr y)
      rw [map_sum] at eq
      change (F μ).subtype y ∈ _
      rw [←eq]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ,j⟩,rfl⟩)
    exact eq_bot_iff.mpr ((Submodule.orthogonal_le hr).trans_eq
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs))
  let B := HilbertBasis.mkOfOrthogonalEqBot orth sp
  have inf : Infinite ι := by
    refine ⟨fun h => ?_⟩
    let := Fintype.ofFinite ι
    exact hd (Module.Finite.of_basis B.toOrthonormalBasis.toBasis)
  let t (i : ι) := i.1
  have ev (i : ι) : T (v i) = t i • v i :=
    mem_eigenspace_iff.mp (b i.1 i.2).property
  have pos (i : ι) : 0 < t i := by
    have h := hp _ (orth.ne_zero i)
    simpa [ev,real_inner_smul_left,real_inner_self_eq_norm_sq,orth.norm_eq_one] using h
  obtain ⟨e,he⟩ := decreasing t pos (finite_above orth hc t ev)
  refine ⟨B.reindex e.symm,t ∘ e,fun i => pos (e i),he,fun i => ?_⟩
  rw [HilbertBasis.reindex_apply,Equiv.symm_symm]
  have hb : ⇑B = v := HilbertBasis.coe_mkOfOrthogonalEqBot orth sp
  rw [hb]
  exact ev _
end
end Robin.Compact
#print axioms Robin.Compact.sorted_basis

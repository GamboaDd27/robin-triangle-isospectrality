import TailBound
/-! Explicit finite-rank approximation of the simplex mass inclusion. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000
def core := Submodule.span ℝ (Set.range embed)

theorem expand_list (l : List Term) :
    ∃ n, ∃ f ∈ layer n, ∀ᵐ z ∂μ,
      proj 0 f z = (supportR .bulk).indicator (fun x : Pt => eval l x.1 x.2) z := by
  induction l with
  | nil =>
    refine ⟨0,0,(layer 0).zero_mem,?_⟩
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with z h
    by_cases hz : z ∈ supportR .bulk <;> simp [hz,eval]
  | cons a l ih =>
    obtain ⟨n,f,hf,e⟩ := ih
    let c := (a.c:ℝ)/denom
    let k := max (a.i+a.j) n
    refine ⟨k,c • v a.i a.j + f,(layer k).add_mem
      ((layer k).smul_mem _ (in_layer (le_max_left _ _))) (layer_mono (le_max_right _ _) hf),?_⟩
    rw [map_add,map_smul,show proj 0 (v a.i a.j) = m a.i a.j from pr0 _]
    filter_upwards [Lp.coeFn_add (c • m a.i a.j) (proj 0 f),
      Lp.coeFn_smul c (m a.i a.j),m_ae a.i a.j,e] with z ha hb hc hd
    rw [ha,Pi.add_apply,hb,Pi.smul_apply,hc,hd,smul_eq_mul]
    by_cases hz : z ∈ supportR .bulk
    · simp only [Set.indicator_of_mem hz,show eval (a::l) = unitTerm a + eval l from rfl,
        Pi.add_apply,unitTerm,c]
      ring
    · simp [hz]

theorem polynomial {f : Space} (hf : f ∈ core) : ∃ k, f ∈ layer k := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    obtain ⟨n,f,hf,e⟩ := expand_list (terms p)
    have eq : embed p = f := by
      apply injective
      rw [pr0]
      apply Lp.ext
      exact (ae .bulk p).trans (Filter.EventuallyEq.symm e)
    exact ⟨n,eq.symm ▸ hf⟩
  | zero => exact ⟨0,(layer 0).zero_mem⟩
  | add a b _ _ ha hb =>
    obtain ⟨n,hn⟩ := ha
    obtain ⟨k,hk⟩ := hb
    exact ⟨max n k,(layer _).add_mem (layer_mono (le_max_left _ _) hn) (layer_mono (le_max_right _ _) hk)⟩
  | smul k x _ hx =>
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,(layer _).smul_mem k hn⟩

theorem projection_bound (n : ℕ) (f : Space) :
    (n:ℝ)^2 * ‖proj 0 f - (image n).starProjection (proj 0 f)‖^2 ≤ 2 * ‖f‖^2 := by
  let C := {g : Space |
    (n:ℝ)^2 * ‖proj 0 g - (image n).starProjection (proj 0 g)‖^2 ≤ 2 * ‖g‖^2}
  have cl : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
  suffices h : (core : Set Space) ⊆ C from closure_minimal h cl (dense f)
  intro g hg
  obtain ⟨k,hk⟩ := polynomial hg
  obtain ⟨u,hu,le⟩ := tail n k g hk
  have hm : ‖proj 0 g - (image n).starProjection (proj 0 g)‖ ≤ ‖proj 0 (g-u)‖ := by
    rw [Submodule.starProjection_minimal,map_sub]
    exact ciInf_le (f := fun x : image n => ‖proj 0 g - (x:Z)‖)
      ⟨0,by rintro _ ⟨x,rfl⟩;exact norm_nonneg _⟩ ⟨proj 0 u,⟨u,hu,rfl⟩⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm 2)
    (sq_nonneg _)).trans (le.trans (Qupper g))

theorem approximation : Compact.Approx (proj 0) := by
  intro ε hε
  obtain ⟨n,h⟩ := exists_nat_gt (2/ε)
  have hn : 2 < (n:ℝ) * ε := (div_lt_iff₀ hε).mp h
  let S := image n
  let N := Module.finrank ℝ S
  let e : S ≃L[ℝ] (Fin N → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [N])
  refine ⟨N,e.toContinuousLinearMap.comp (S.orthogonalProjectionOnto.comp (proj 0)),
    S.subtypeL.comp e.symm.toContinuousLinearMap,?_⟩
  intro f
  change ‖proj 0 f - (e.symm (e (S.orthogonalProjectionOnto (proj 0 f))) : S).val‖ ≤ _
  rw [e.symm_apply_apply,Submodule.coe_orthogonalProjectionOnto_apply]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by
    by_contra! he
    linarith [mul_nonpos_of_nonpos_of_nonneg he hε.le] : 0 < (n:ℝ)))
  apply (projection_bound n f).trans
  rw [mul_pow,←mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem rellich : IsCompactOperator (proj 0) := approximation.compact
def reference := domain injective (dim injective) approximation

theorem system {p : V} (hp : Chart p) :
    ∃ mus, Nonempty (LocalPair.System reference.ref.M (reference.ref.q 1 p) mus) :=
  reference.spectral hp

end
end Robin.Simplex
#print axioms Robin.Simplex.rellich
#print axioms Robin.Simplex.system

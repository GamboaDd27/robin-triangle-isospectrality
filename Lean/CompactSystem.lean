import CompactBasis
import Variational
/-!
Hilbert-space realization of the Robin series. The space X carries the
shifted energy and J is the embedding into the mass space L.
-/
namespace Robin.Compact
open Robin.LocalPair
noncomputable section
set_option maxHeartbeats 3000000
variable {H X L : Type} [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {M Q : Form H}

theorem ofEmbedding (e : H ≃ₗ[ℝ] X) (J : X →L[ℝ] L)
    (hd : ¬FiniteDimensional ℝ X) (hc : IsCompactOperator J) (hi : Function.Injective J)
    (hm : ∀ f g, inner ℝ (J (e f)) (J (e g)) = M f g)
    (hq : ∀ f g, inner ℝ (e f) (e g) = Q f g + 4*M f g) :
    ∃ μ, Nonempty (System M Q μ) := by
  let T := J.adjoint.comp J
  have hTa (u v : X) : inner ℝ (T u) v = inner ℝ (J u) (J v) :=
    J.adjoint_inner_left _ _
  have hTb (u v : X) : inner ℝ u (T v) = inner ℝ (J u) (J v) :=
    J.adjoint_inner_right _ _
  have hT : (T : Module.End ℝ X).IsSymmetric :=
    fun x y => (hTa x y).trans (hTb x y).symm
  have ht : IsCompactOperator T := hc.clm_comp J.adjoint
  have pos (u : X) (h : u ≠ 0) : 0 < inner ℝ (T u) u := by
    rw [hTa,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun he => h (hi (he.trans (map_zero J).symm))))
  obtain ⟨b,t,hp,ho,he⟩ := sorted_basis ht hT pos hd
  let a (i : ℕ) := Real.sqrt (t i)
  have ap (i : ℕ) : 0 < a i := Real.sqrt_pos.mpr (hp i)
  have asq (i : ℕ) : (a i)^2 = t i := Real.sq_sqrt (hp i).le
  let φ (i : ℕ) := e.symm ((a i)⁻¹ • b i)
  have eφ (i : ℕ) : e (φ i) = (a i)⁻¹ • b i := e.apply_symm_apply _
  have co (f : H) (i : ℕ) : M f (φ i) = a i * inner ℝ (e f) (b i) := by
    rw [←hm,←hTb,eφ,map_smul,he,real_inner_smul_right,real_inner_smul_right,←asq]
    have := (ap i).ne'
    field_simp
  have mass (f : H) : HasSum (fun i => (M f (φ i))^2) (M f f) := by
    have h := b.hasSum_inner_mul_inner (T (e f)) (e f)
    rw [hTa,hm] at h
    refine h.congr_fun fun i => ?_
    rw [hTa,←hTb,he,real_inner_smul_right,real_inner_comm (e f),co,mul_pow,asq]
    ring
  let μ (i : ℕ) := (t i)⁻¹ - 4
  refine ⟨μ,⟨⟨φ,?_,?_,?_,mass,?_⟩⟩⟩
  · intro i j h
    exact sub_le_sub (show (t i)⁻¹ ≤ (t j)⁻¹ from
      (inv_le_inv₀ (hp i) (hp j)).mpr (ho h)) le_rfl
  · intro i j
    rw [co,eφ,real_inner_smul_left,orthonormal_iff_ite.mp b.orthonormal]
    split
    · subst j
      have := (ap i).ne'
      field_simp
    · ring
  · intro f i
    have h := hq f (φ i)
    rw [eφ,real_inner_smul_right,co] at h
    rw [co,show μ i = (t i)⁻¹ - 4 from rfl,←asq,eq_sub_iff_add_eq.mpr h.symm]
    have := (ap i).ne'
    field_simp
  · intro f
    have h := (b.hasSum_inner_mul_inner (e f) (e f)).sub ((mass f).mul_left 4)
    rw [hq,add_sub_cancel_right] at h
    refine h.congr_fun fun i => ?_
    simp only [μ,co,real_inner_comm (e f),←asq]
    have := (ap i).ne'
    field_simp

end
end Robin.Compact
#print axioms Robin.Compact.ofEmbedding

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Enumerate a positive compact spectrum with multiplicities. -/
namespace Robin.Compact
open Module
noncomputable section
set_option maxHeartbeats 2000000

theorem decreasing {ι : Type} [Infinite ι] (t : ι → ℝ) (pos : ∀ i, 0 < t i)
    (small : ∀ c : ℝ, 0 < c → Set.Finite {i | c ≤ t i}) :
    ∃ e : ℕ ≃ ι, Antitone (t ∘ e) := by
  classical
  have best (s : Finset ι) : ∃ i, i ∉ s ∧ ∀ j, j ∉ s → t j ≤ t i := by
    obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset s
    let a := (small _ (pos k)).toFinset \ s
    have ha (j : ι) : j ∈ a ↔ t k ≤ t j ∧ j ∉ s := by simp [a]
    have h := (ha k).mpr ⟨le_rfl,hk⟩
    obtain ⟨i,hi,hmax⟩ := a.exists_max_image t ⟨_,h⟩
    refine ⟨i,((ha i).mp hi).2,fun j hj => ?_⟩
    rcases le_total (t k) (t j) with h'|h'
    · exact hmax j ((ha j).mpr ⟨h',hj⟩)
    · exact h'.trans (hmax k h)
  choose pick fresh good using best
  let used : ℕ → Finset ι := Nat.rec ∅ (fun _ s => insert (pick s) s)
  let f (n : ℕ) := pick (used n)
  have step (n) : used (n+1) = insert (f n) (used n) := rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => by
    rw [step]
    exact Finset.subset_insert _ _
  have mem {n m} (h : n < m) : f n ∈ used m :=
    mono (Nat.succ_le_of_lt h) (Finset.mem_insert_self _ _)
  have inj : Function.Injective f := by
    intro n m h
    rcases lt_trichotomy n m with a|a|a
    · exact False.elim (fresh (used m) (h ▸ mem a : f m ∈ used m))
    · exact a
    · exact False.elim (fresh (used n) (h.symm ▸ mem a : f n ∈ used n))
  have sur : Function.Surjective f := by
    intro j
    by_contra hn
    have miss (n) : j ∉ used n := by
      induction n with
      | zero => exact Finset.notMem_empty _
      | succ n ih =>
        rw [step, Finset.mem_insert]
        rintro (h|h)
        · exact hn ⟨_,h.symm⟩
        · exact ih h
    apply Set.infinite_range_of_injective inj
    apply (small _ (pos j)).subset
    rintro _ ⟨n,rfl⟩
    exact good (used n) _ (miss n)
  refine ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun n m h => ?_⟩
  exact good (used n) (f m) fun a => fresh (used m) (mono h a)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
theorem finite_above {ι : Type} {v : ι → X} (orth : Orthonormal ℝ v)
    {T : X →L[ℝ] X} (hc : IsCompactOperator T) (t : ι → ℝ)
    (ev : ∀ i, T (v i) = t i • v i) (c : ℝ) (cp : 0 < c) :
    Set.Finite {i | c ≤ t i} := by
  classical
  obtain ⟨K,hK,inc⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨S,_,hs,cov⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (c/2) (by linarith)
  have near (i : ι) : ∃ x : S, dist (T (v i)) x < c/2 := by
    have h : T (v i) ∈ K := inc ⟨v i,by simp [Metric.mem_closedBall,orth.norm_eq_one],rfl⟩
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (cov h)
    obtain ⟨hx,h⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨x,hx⟩,h⟩
  choose f close using near
  let := hs.fintype
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun i : {i | c ≤ t i} => f i.val)
  rintro ⟨i,hi⟩ ⟨j,hj⟩ (h : f i = f j)
  apply Subtype.ext
  change i = j
  by_contra hij
  have low : c ≤ dist (T (v i)) (T (v j)) := by
    rw [dist_eq_norm]
    have l := real_inner_le_norm (v i) (T (v i) - T (v j))
    rw [orth.norm_eq_one,one_mul,inner_sub_right,ev,ev,real_inner_smul_right,
        real_inner_smul_right,real_inner_self_eq_norm_sq,orth.norm_eq_one,
        orth.inner_eq_zero hij] at l
    change c ≤ t i at hi
    rw [ev,ev]
    linarith
  have u := dist_triangle_right (T (v i)) (T (v j)) (f i : X)
  rw [h] at u
  have h' := close i
  rw [h] at h'
  linarith [close j]
end
end Robin.Compact
#print axioms Robin.Compact.decreasing
#print axioms Robin.Compact.finite_above

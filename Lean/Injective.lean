import Bubbles
/-! No spurious derivative or trace survives when the interior component vanishes. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000

theorem ibp1 (f : Space) (hf : proj 0 f = 0) (p : P) :
    inner ℝ (proj 1 f) (put .bulk p) =
      inner ℝ (edge 1 f) (put .diagonal p) - inner ℝ (edge 2 f) (put .left p) := by
  have h := extend (fun g => inner ℝ (put .bulk (ds p)) (proj 0 g) +
      inner ℝ (put .bulk p) (proj 1 g) - (inner ℝ (put .diagonal p) (edge 1 g) -
      inner ℝ (put .left p) (edge 2 g)))
    (by fun_prop) (by intros; simp only [map_add,inner_add_right]; ring)
    (by intros; simp only [map_smul,real_inner_smul_right]; ring)
    (by
      intro a
      rw [pr0,pr1,side_eval,side_eval,show region 1 = .diagonal from rfl,
        show region 2 = .left from rfl,pairing,pairing,pairing,pairing]
      exact sub_eq_zero.mpr (green_s p a)) f
  rw [hf,inner_zero_right,zero_add,real_inner_comm,real_inner_comm (edge 1 f),
    real_inner_comm (edge 2 f)] at h
  exact sub_eq_zero.mp h

theorem vanish1 (f : Space) (hf : proj 0 f = 0) : proj 1 f = 0 := by
  refine test_weight (proj 1) f (safe .bulk (wgt false))
    (safe_meas .bulk (wgt false) (by unfold wgt xy; simp; fun_prop)) (pos_wgt _) ?_
  intro p
  rw [pr1]
  let q := X (ds p)
  refine ⟨bubble .bulk q,bubble_mult false (ds p),?_⟩
  have a := congrArg (fun z => inner ℝ (edge 1 f) z) (bubble_diag q)
  have b := congrArg (fun z => inner ℝ (edge 2 f) z) (bubble_left (ds p))
  change inner ℝ (edge 2 f) (bubble .left q) = inner ℝ (edge 2 f) 0 at b
  simp only [bubble,inner_sub_right,inner_zero_right] at a b
  simp only [bubble,inner_sub_right,ibp1 f hf]
  linarith only [a,b]

theorem ibp2 (f : Space) (hf : proj 0 f = 0) (p : P) :
    inner ℝ (proj 2 f) (put .bulk p) =
      inner ℝ (edge 1 f) (put .diagonal p) - inner ℝ (edge 0 f) (put .bottom p) := by
  have h := extend (fun g => inner ℝ (put .bulk (dt p)) (proj 0 g) +
      inner ℝ (put .bulk p) (proj 2 g) - (inner ℝ (put .diagonal p) (edge 1 g) -
      inner ℝ (put .bottom p) (edge 0 g)))
    (by fun_prop) (by intros; simp only [map_add,inner_add_right]; ring)
    (by intros; simp only [map_smul,real_inner_smul_right]; ring)
    (by
      intro a
      rw [pr0,pr2,side_eval,side_eval,show region 1 = .diagonal from rfl,
        show region 0 = .bottom from rfl,pairing,pairing,pairing,pairing]
      exact sub_eq_zero.mpr (green_t p a)) f
  rw [hf,inner_zero_right,zero_add,real_inner_comm,real_inner_comm (edge 1 f),
    real_inner_comm (edge 0 f)] at h
  exact sub_eq_zero.mp h

theorem vanish2 (f : Space) (hf : proj 0 f = 0) : proj 2 f = 0 := by
  refine test_weight (proj 2) f (safe .bulk (wgt true))
    (safe_meas .bulk (wgt true) (by unfold wgt xy; simp; fun_prop)) (pos_wgt _) ?_
  intro p
  rw [pr2]
  let q := Y (dt p)
  refine ⟨bubble .bulk q,bubble_mult true (dt p),?_⟩
  have a := congrArg (fun z => inner ℝ (edge 1 f) z) (bubble_diag q)
  have b := congrArg (fun z => inner ℝ (edge 0 f) z) (bubble_bottom (dt p))
  change inner ℝ (edge 0 f) (bubble .bottom q) = inner ℝ (edge 0 f) 0 at b
  simp only [bubble,inner_sub_right,inner_zero_right] at a b
  simp only [bubble,inner_sub_right,ibp2 f hf]
  linarith only [a,b]


theorem traceDiag (f : Space) (hf : proj 0 f = 0) : edge 1 f = 0 := by
  refine test_weight (edge 1) f (safe .diagonal Prod.fst) (safe_meas _ _ continuous_fst) ?_ ?_
  · filter_upwards [ae_regular] with z hz
    by_cases h : z ∈ supportR .diagonal
    · rw [safe,ite_eq_left h]
      exact ⟨lt_of_le_of_ne h.1.1 hz.1.symm,h.1.2⟩
    · simp [safe,h]
  intro p
  rw [side_eval,show region 1 = .diagonal from rfl]
  refine ⟨put .diagonal (X p),?_,?_⟩
  · filter_upwards [ae .diagonal (X p),ae .diagonal p] with z h k
    rw [h,k]
    by_cases hz : z ∈ supportR .diagonal <;> simp [extR,hz,safe,atR,timesX]
  · have h := ibp1 f hf (X p)
    have e : put .left (X p) = 0 := by
      apply Lp.ext
      filter_upwards [ae .left (X p),Lp.coeFn_zero ℝ 2 μ] with z h k
      rw [h,k]
      by_cases hz : z ∈ supportR .left <;> simp [extR,hz,atR,timesX]
    rwa [vanish1 f hf,inner_zero_left,e,inner_zero_right,sub_zero,eq_comm] at h

theorem traceEnds (f : Space) (hf : proj 0 f = 0) : edge 0 f = 0 ∧ edge 2 f = 0 := by
  have h₀ : ∀ p, inner ℝ (edge 0 f) (put .bottom p) = 0 := by
    intro p
    have h := ibp2 f hf p
    simpa [vanish2 f hf,traceDiag f hf] using h.symm
  have h₂ : ∀ p, inner ℝ (edge 2 f) (put .left p) = 0 := by
    intro p
    have h := ibp1 f hf p
    simpa [vanish1 f hf,traceDiag f hf] using h.symm
  constructor
  · apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    apply orth (edge 0) _ _ f
    intro p
    rw [side_eval]
    exact h₀ _
  · apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    apply orth (edge 2) _ _ f
    intro p
    rw [side_eval]
    exact h₂ _

theorem injective : Function.Injective (proj 0) := by
  suffices h : ∀ f, proj 0 f = 0 → f = 0 by
    intro f g e
    exact sub_eq_zero.mp (h _ ((map_sub (proj 0) f g).trans (sub_eq_zero.mpr e)))
  intro f hf
  have c := control f
  rw [Fin.sum_univ_three,hf,vanish1 f hf,vanish2 f hf,traceDiag f hf,
      (traceEnds f hf).1,(traceEnds f hf).2] at c
  simpa using c
end
end Robin.Simplex
#print axioms Robin.Simplex.injective

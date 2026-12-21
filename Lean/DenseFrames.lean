import WeakInterior
/-! Min-max on any dense collection of trial vectors. The strict
Rayleigh inequalities on the compact coefficient sphere persist on
one common neighborhood of the whole frame. -/
namespace Robin.DenseFrames
open Robin.LocalPair Set Metric Finset
noncomputable section
set_option maxHeartbeats 4000000
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {M Q : Form H} {μ : ℕ → ℝ} {k : ℕ}
def comb (x : Fin (k+1) → H) (c : Fin (k+1) → ℝ) : H := ∑ i, c i • x i
def frame (x : Fin (k+1) → H) : (Fin (k+1) → ℝ) →ₗ[ℝ] H where
  toFun := comb x
  map_add' a b := by simp [comb,add_smul,sum_add_distrib]
  map_smul' r a := by simp [comb,mul_smul,Finset.smul_sum]

def Below (M Q : Form H) (x : Fin (k+1) → H) (L : ℝ) :=
  ∀ c : Fin (k+1) → ℝ, ‖c‖ = 1 → 0 < M (comb x c) (comb x c) ∧
    Q (comb x c) (comb x c) < L * M (comb x c) (comb x c)

theorem lower (s : System M Q μ) {x : Fin (k+1) → H} {L : ℝ}
    (h : Below M Q x L) : μ k < L := by
  let T : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun i : Fin k => (M.flip (s.φ i.val)).comp (frame x)
  have hn : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let c := ‖u‖⁻¹ • u
  have hc : ‖c‖ = 1 := by
    rw [show c = ‖u‖⁻¹ • u from rfl,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_nonneg
      (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  have e : c ∈ T.ker := T.ker.smul_mem _ hu
  have h0 (j : ℕ) (hj : j < k) : M (comb x c) (s.φ j) = 0 :=
    congrFun (LinearMap.mem_ker.mp e) ⟨j,hj⟩
  obtain ⟨p,l⟩ := h c hc
  exact lt_of_mul_lt_mul_right ((s.lower k (comb x c) h0).trans_lt l) p.le

theorem upper (s : System M Q μ) (m : Continuous (fun f => M f f))
    (q : Continuous (fun f => Q f f)) {D : Set H} (hd : Dense D)
    {L : ℝ} (h : μ k < L) :
    ∃ x : Fin (k+1) → H, (∀ i, x i ∈ D) ∧ Below M Q x L := by
  let F := Fin (k+1) → H
  let C := Fin (k+1) → ℝ
  let v : F := fun i => s.φ i.val
  let b := fun z : F × C => comb z.1 z.2
  let W := {z : F × C | 0 < M (b z) (b z) ∧ Q (b z) (b z) < L*M (b z) (b z)}
  have cb : Continuous b := by
    unfold b comb
    exact continuous_finsetSum _ fun i _ => by fun_prop
  have op : IsOpen W := (isOpen_lt (continuous_const (y:=(0:ℝ))) (m.comp cb)).inter
    (isOpen_lt (q.comp cb) ((continuous_const (y:=L)).mul (m.comp cb)))
  have sub : ({v} : Set F) ×ˢ sphere (0:C) 1 ⊆ W := by
    rintro ⟨x,c⟩ ⟨hx,hc⟩
    change x = v at hx
    subst x
    have ne : c ≠ 0 := by
      intro e
      simp [e] at hc
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    change 0 < M (s.vec c) (s.vec c) ∧ Q (s.vec c) (s.vec c) < L*M (s.vec c) (s.vec c)
    rw [s.energy_vec,s.mass_vec]
    have hp : 0 < ∑ j, c j ^ 2 :=
      sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
    refine ⟨hp,lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h hp)⟩
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (s.ordered (show j.val ≤ k by omega)) (sq_nonneg _)
  obtain ⟨U,V,o,_,hu,hv,Huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0:C) 1) op sub
  have hd' : Dense (Set.univ.pi (fun _ : Fin (k+1) => D)) := dense_pi _ (fun _ _ => hd)
  obtain ⟨x,hx,hU⟩ := hd'.exists_mem_open o ⟨v,hu rfl⟩
  refine ⟨x,fun i => hx i (Set.mem_univ _),fun c hc => ?_⟩
  exact Huv (a:=(x,c)) ⟨hU,hv (by simpa [mem_sphere] using hc)⟩
end
end Robin.DenseFrames
#print axioms Robin.DenseFrames.upper

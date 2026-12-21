import Pullback
/-! The variational eigenvalue is defined purely from the two forms.
The four slice-mean conditions now act on the whole form domain. -/
namespace Robin.LocalPair
open Finset
noncomputable section
set_option maxHeartbeats 3500000
variable {H : Type} [AddCommGroup H] [Module ℝ H]
variable {M Q : Form H} {μ : ℕ → ℝ}

def levels (M Q : Form H) (k : ℕ) : Set ℝ :=
  {a | ∃ U : (Fin (k+1) → ℝ) →ₗ[ℝ] H, ∀ c,
    M (U c) (U c) = ∑ i, (c i)^2 ∧ Q (U c) (U c) ≤ a * M (U c) (U c)}

def value (M Q : Form H) (k : ℕ) := sInf (levels M Q k)

def System.frame (s : System M Q μ) (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] H where
  toFun c := s.vec c
  map_add' c d := by simp [System.vec,add_smul,sum_add_distrib]
  map_smul' a c := by simp [System.vec,mul_smul,Finset.smul_sum]

theorem System.minmax (s : System M Q μ) (k : ℕ) : value M Q k = μ k := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨s.frame (k+1),?_⟩
    intro c
    refine ⟨s.mass_vec c,?_⟩
    change Q (s.vec c) (s.vec c) ≤ μ k * M (s.vec c) (s.vec c)
    rw [s.energy_vec,s.mass_vec,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (s.ordered (show i.val ≤ k by omega)) (sq_nonneg _)
  · rintro a ⟨U,hU⟩
    let T : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      LinearMap.pi fun i : Fin k => (M.flip (s.φ i.val)).comp U
    have hn : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have h0 (j : ℕ) (hj : j < k) : M (U u) (s.φ j) = 0 :=
      congrFun (LinearMap.mem_ker.mp hu) ⟨j,hj⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    have hp : 0 < M (U u) (U u) := by
      rw [(hU u).1]
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
    exact le_of_mul_le_mul_right ((s.lower k (U u) h0).trans (hU u).2) hp

structure Partition (M Q : Form H) where
  integrals : H →ₗ[ℝ] (Fin 4 → ℝ)
  restrict : ∀ f, integrals f = 0 → 161*M f f ≤ Q f f

def Partition.slices (b : Partition M Q) (s : System M Q μ) : Slices μ where
  integrals := b.integrals.comp (s.frame 5)
  restrict u h := by
    have r := b.restrict (s.vec u) h
    rwa [s.mass_vec,s.energy_vec] at r

theorem Partition.bound (b : Partition M Q) (s : System M Q μ) : 161 ≤ value M Q 4 := by
  rw [s.minmax]
  exact fifth s.ordered (b.slices s)

end
end Robin.LocalPair
#print axioms Robin.LocalPair.System.minmax
#print axioms Robin.LocalPair.Partition.bound

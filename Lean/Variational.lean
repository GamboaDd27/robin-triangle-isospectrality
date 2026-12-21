import Certificate
/-!
Eigenvalue comparison without assuming min-max. Two mass-orthonormal
eigenbases with the form-domain expansions are the spectral input.
-/
namespace Robin.LocalPair
open Finset
noncomputable section
set_option maxHeartbeats 4000000
variable {H : Type} [AddCommGroup H] [Module ℝ H]
abbrev Form (H : Type) [AddCommGroup H] [Module ℝ H] := H →ₗ[ℝ] H →ₗ[ℝ] ℝ

structure System (M Q : Form H) (μ : ℕ → ℝ) where
  φ : ℕ → H
  ordered : Monotone μ
  ortho : ∀ j k, M (φ j) (φ k) = if j=k then 1 else 0
  weak : ∀ f j, Q f (φ j) = μ j * M f (φ j)
  mass : ∀ f, HasSum (fun j => (M f (φ j))^2) (M f f)
  energy : ∀ f, HasSum (fun j => μ j * (M f (φ j))^2) (Q f f)

variable {M Q R : Form H} {μ ν : ℕ → ℝ} {n : ℕ}
namespace System
variable (s : System M Q μ)

def vec (c : Fin n → ℝ) : H := ∑ i, c i • s.φ i.val

theorem coeff (c : Fin n → ℝ) (j : Fin n) : M (s.vec c) (s.φ j.val) = c j := by
  simp [vec,map_sum,LinearMap.sum_apply,s.ortho,Fin.val_inj]

theorem mass_vec (c : Fin n → ℝ) : M (s.vec c) (s.vec c) = ∑ i, c i ^ 2 := by
  conv_lhs => arg 2; rw [vec]
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,s.coeff,smul_eq_mul,sq]

theorem energy_vec (c : Fin n → ℝ) :
    Q (s.vec c) (s.vec c) = ∑ i, μ i.val*c i ^ 2 := by
  conv_lhs => arg 2; rw [vec]
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,s.weak,s.coeff,smul_eq_mul]
  ring

theorem residual_vec (f : H) (c : Fin n → ℝ) (E : ℝ) :
    Q f (s.vec c)-E*M f (s.vec c) =
      ∑ i, (μ i.val-E)*M f (s.φ i.val)*c i := by
  unfold vec
  rw [map_sum,map_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [map_smul,map_smul,s.weak,smul_eq_mul,smul_eq_mul]
  ring

theorem lower (k : ℕ) (f : H) (hf : ∀ j < k, M f (s.φ j) = 0) :
    μ k * M f f ≤ Q f f := by
  apply hasSum_le _ ((s.mass f).mul_left _) (s.energy f)
  intro j
  rcases lt_or_ge j k with h|h
  · simp [hf j h]
  · exact mul_le_mul_of_nonneg_right (s.ordered h) (sq_nonneg _)

def project (t : System M R ν) (k : ℕ) : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun c j := M (s.vec c) (t.φ j.val)
  map_add' c d := by
    ext j
    simp [vec,add_smul,sum_add_distrib]
  map_smul' a c := by
    ext j
    simp [vec,mul_smul,← Finset.smul_sum]

include s in
theorem compare (t : System M R ν) (k : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ f, R f f ≤ a * Q f f) : ν k ≤ a * μ k := by
  have hn : (s.project t k).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have h0 (j : ℕ) (hj : j < k) : M (s.vec u) (t.φ j) = 0 :=
    congrFun (LinearMap.mem_ker.mp hu) ⟨j,hj⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have hp : 0 < M (s.vec u) (s.vec u) := by
    rw [s.mass_vec]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  have hi : Q (s.vec u) (s.vec u) ≤ μ k * M (s.vec u) (s.vec u) := by
    rw [s.mass_vec,s.energy_vec,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (s.ordered (show i.val ≤ k by omega)) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  exact (t.lower k _ h0).trans ((h _).trans (mul_le_mul_of_nonneg_left hi ha))

end System

theorem cont_spectrum (S : V → ℕ → ℝ) (P : V → V) (M : Form H) (Q : V → Form H)
    (basis : ∀ x ∈ Cube, System M (Q x) (S (P x)))
    (move : ∀ x ∈ Cube, ∀ y ∈ Cube, ∀ f, Q y f f ≤ (1+20*dist y x)*Q x f f)
    (hi : ∀ x ∈ Cube, ∀ i : Fin 3, S (P x) i.val ≤ 86) :
    ContinuousOn (fun x => first3 S (P x)) Cube := by
  have h (x : V) (hx : x ∈ Cube) (y : V) (hy : y ∈ Cube) (i : Fin 3) :
      S (P y) i.val - S (P x) i.val ≤ 1720 * dist y x := by
    have hd := dist_nonneg (x:=y) (y:=x)
    have b := (basis x hx).compare (basis y hy) i.val (1+20*dist y x)
      (by positivity) (move x hx y hy)
    linarith only [b,mul_le_mul_of_nonneg_left (hi x hx i) hd]
  apply continuousOn_pi.mpr
  intro i
  apply Metric.continuousOn_iff.mpr
  intro x hx ε he
  refine ⟨ε/1720,by positivity,?_⟩
  intro y hy d
  rw [Real.dist_eq]
  have l := h y hy x hx i
  rw [dist_comm] at l
  exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨h x hx y hy i,l⟩) (by linarith)

end
end Robin.LocalPair
#print axioms Robin.LocalPair.cont_spectrum

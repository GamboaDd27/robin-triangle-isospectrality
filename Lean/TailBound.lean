import Degree
/-! Split polynomial degree spaces by orthogonal projections in the mass norm. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000

def gens (n : ℕ) : Set Space := {x | ∃ i j : ℕ, i+j ≤ n ∧ v i j = x}
def layer (n : ℕ) := Submodule.span ℝ (gens n)
def image (n : ℕ) := (layer n).map (proj 0).toLinearMap
theorem layer_mono : Monotone layer := by
  intro n k h
  apply Submodule.span_mono
  rintro x ⟨i,j,hij,rfl⟩
  exact ⟨i,j,hij.trans h,rfl⟩
theorem in_layer {i j n : ℕ} (h : i+j ≤ n) : v i j ∈ layer n :=
  Submodule.subset_span ⟨i,j,h,rfl⟩

instance fd (n : ℕ) : FiniteDimensional ℝ (layer n) := by
  apply FiniteDimensional.span_of_finite
  apply (Set.finite_range (fun p : Fin (n+1) × Fin (n+1) => v p.1.val p.2.val)).subset
  rintro x ⟨i,j,hij,rfl⟩
  exact ⟨⟨⟨i,by omega⟩,⟨j,by omega⟩⟩,rfl⟩
instance idim (n : ℕ) : FiniteDimensional ℝ (image n) := by
  unfold image
  infer_instance

theorem leading (n : ℕ) (r : Space) (orth : ∀ i j, i+j < n → ip r (v i j) = 0)
    (u : Space) (hu : u ∈ layer n) : Q r u = cost n * ip r u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,hij,rfl⟩ := hx
    rw [triangular]
    have a : (i:ℝ)^2 * ip r (v (i-1) j) = 0 := by
      by_cases e : i=0
      · simp [e]
      · rw [orth _ _ (by omega),mul_zero]
    have b : (j:ℝ)^2 * ip r (v i (j-1)) = 0 := by
      by_cases e : j=0
      · simp [e]
      · rw [orth _ _ (by omega),mul_zero]
    rw [a,b,sub_zero,sub_zero]
    rcases hij.eq_or_lt with e|e
    · rw [e]
    · rw [orth _ _ e,mul_zero,mul_zero]
  | zero => simp [rewriteQ,ip,radial,show ∀ b, times b 0 = 0 from by
      intro b
      apply Lp.ext
      filter_upwards [tm b 0,Lp.coeFn_zero ℝ 2 μ] with z h e
      simp [h]]
  | add a b _ _ ha hb => rw [addQ,ha,hb,←mul_add];simp [ip,inner_add_right]
  | smul k x _ hx =>
    rw [smulQ,hx]
    simp only [ip,map_smul,real_inner_smul_right]
    ring

theorem splitAt (k : ℕ) (f : Space) :
    ∃ g ∈ layer k, ∀ u ∈ layer k, ip (f-g) u = 0 := by
  obtain ⟨g,hg,h⟩ := (image k).starProjection_apply_mem (proj 0 f)
  refine ⟨g,hg,fun u hu => ?_⟩
  change proj 0 g = _ at h
  rw [ip,map_sub,h]
  exact ((image k).mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal _)
    _ ⟨u,hu,rfl⟩

theorem tail (n k : ℕ) (f : Space) (hf : f ∈ layer k) :
    ∃ u ∈ layer n, (n:ℝ)^2 * ‖proj 0 (f-u)‖^2 ≤ Q f f := by
  induction k generalizing f with
  | zero =>
    refine ⟨f,layer_mono (Nat.zero_le n) hf,?_⟩
    rw [leading 0 f (by intros; omega) f hf]
    simp [cost]
  | succ k ih =>
    obtain ⟨g,hg,ort⟩ := splitAt k f
    obtain ⟨u,hu,est⟩ := ih g hg
    let r := f-g
    have hr : r ∈ layer (k+1) := (layer _).sub_mem hf (layer_mono (Nat.le_succ k) hg)
    have e := leading (k+1) r (fun i j h => ort _ (in_layer (by omega)))
    have cross : Q r g = 0 := by rw [e g (layer_mono (Nat.le_succ k) hg),show ip r g = 0 from ort g hg,mul_zero]
    have dec : Q f f = cost (k+1) * ‖proj 0 r‖^2 + Q g g := by
      have m : f = r+g := (sub_add_cancel f g).symm
      rw [m,addQ,symmetric _ r,symmetric _ g,addQ,addQ,symmetric g r,cross,
        e r hr,ip,real_inner_self_eq_norm_sq]
      ring
    rw [dec]
    by_cases h : k+1 ≤ n
    · refine ⟨r+u,(layer _).add_mem (layer_mono h hr) hu,?_⟩
      rw [show f-(r+u)=g-u from by unfold r; abel]
      exact est.trans (le_add_of_nonneg_left (by unfold cost; positivity))
    · refine ⟨u,hu,?_⟩
      have vo : ip r (g-u) = 0 :=
        ort _ ((layer k).sub_mem hg (layer_mono (by omega : n ≤ k) hu))
      unfold ip at vo
      rw [show f-u=r+(g-u) from by unfold r;abel,map_add,norm_add_sq_real,vo,
        mul_zero,add_zero,mul_add]
      have z : (n:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ k+1)
      have a : (n:ℝ)^2 ≤ cost (k+1) := by
        unfold cost
        nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) z 2]
      exact add_le_add (mul_le_mul_of_nonneg_right a (sq_nonneg _)) est
end
end Robin.Simplex
#print axioms Robin.Simplex.tail

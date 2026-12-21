import Injective
import Unbounded
/-! Weighted simplex form with polynomial eigenvalues n(n+2).
Use the two coordinate multipliers on the unit simplex, extended by zero. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000

def coord (b : Bool) := (supportR .bulk).indicator (xy b)
theorem cmem (b : Bool) (u : Z) : MemLp (fun z => coord b z * u z) 2 μ := by
  have h : Continuous (xy b) := by unfold xy; cases b <;> simp <;> fun_prop
  refine (Lp.memLp u).of_le ((h.aestronglyMeasurable.indicator
    (compact .bulk).measurableSet).mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with z
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  by_cases hz : z ∈ supportR .bulk
  · rw [coord,Set.indicator_of_mem hz,Real.norm_eq_abs,abs_le]
    obtain ⟨⟨a,c⟩,d,e⟩ := hz
    change z.2 ≤ 1-z.1 at e
    cases b <;> simp [xy] <;> constructor <;> linarith
  · simp [coord,hz]

def times (b : Bool) (u : Z) := (cmem b u).toLp _
theorem tm (b : Bool) (u : Z) : ∀ᵐ z ∂μ, times b u z = coord b z * u z := (cmem b u).coeFn_toLp
theorem dual (b : Bool) (u v : Z) : inner ℝ (times b u) v = inner ℝ u (times b v) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tm b u,tm b v] with z hu hv
  rw [Real.inner_apply,Real.inner_apply,hu,hv]
  ring

theorem diag_le (b : Bool) (u : Z) : inner ℝ (times b u) u ≤ ‖u‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (times b u) u) (L2.integrable_inner (𝕜 := ℝ) u u) ?_
  filter_upwards [tm b u] with z hz
  rw [Real.inner_apply,Real.inner_apply,hz,mul_assoc]
  apply mul_le_of_le_one_left (mul_self_nonneg _)
  by_cases h : z ∈ supportR .bulk
  · rw [coord,Set.indicator_of_mem h]
    obtain ⟨⟨a,c⟩,_,e⟩ := h
    change z.2 ≤ 1-z.1 at e
    cases b <;> simp [xy] <;> linarith
  · simp [coord,h]

def radial (f : Space) := times false (proj 1 f) + times true (proj 2 f)
def Q (f g : Space) :=
  inner ℝ (times false (proj 1 f)) (proj 1 g) +
  inner ℝ (times true (proj 2 f)) (proj 2 g) - inner ℝ (radial f) (radial g)
theorem symmetric (f g : Space) : Q f g = Q g f := by
  rw [Q,Q,dual false,dual true,real_inner_comm (times false (proj 1 g)),
    real_inner_comm (times true (proj 2 g)),real_inner_comm (radial g)]

theorem rewriteQ (f g : Space) :
    Q f g = inner ℝ (proj 1 f) (times false (proj 1 g)) +
    inner ℝ (proj 2 f) (times true (proj 2 g)) -
    (inner ℝ (proj 1 f) (times false (radial g)) + inner ℝ (proj 2 f) (times true (radial g))) := by
  rw [Q,show radial f = times false (proj 1 f) + times true (proj 2 f) from rfl,inner_add_left,dual,dual,dual,dual]

theorem addQ (f g u : Space) : Q f (g+u) = Q f g + Q f u := by
  rw [symmetric,symmetric f g,symmetric f u,rewriteQ,rewriteQ,rewriteQ]
  simp only [map_add,inner_add_left]
  ring

theorem smulQ (f g : Space) (k : ℝ) : Q f (k • g) = k*Q f g := by
  rw [symmetric,symmetric f g,rewriteQ,rewriteQ]
  simp only [map_smul,real_inner_smul_left]
  ring

theorem Qupper (f : Space) : Q f f ≤ 2*‖f‖^2 := by
  have h (i : Fin 6) : ‖proj i f‖^2 ≤ ‖f‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le f.val i) _
  unfold Q
  rw [real_inner_self_eq_norm_sq]
  linarith only [diag_le false (proj 1 f),diag_le true (proj 2 f),h 1,h 2,sq_nonneg ‖radial f‖]

end
end Robin.Simplex

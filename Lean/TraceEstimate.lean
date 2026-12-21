import PositiveTheorem
/-! A trace bound using only the interior value and the two first derivatives.
The vector field (3s-1,3t-1) has unit pairing with all three parameter conormals. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000

theorem times_m (i j : ℕ) :
    times false (m i j) = m (i+1) j ∧ times true (m i j) = m i (j+1) := by
  constructor <;> apply Lp.ext
  · filter_upwards [tm false (m i j),m_ae i j,m_ae (i+1) j] with z a b c
    rw [a,b,c]
    by_cases h : z ∈ supportR .bulk <;> simp [coord,h,xy,pow_succ]
    ring
  · filter_upwards [tm true (m i j),m_ae i j,m_ae i (j+1)] with z a b c
    rw [a,b,c]
    by_cases h : z ∈ supportR .bulk <;> simp [coord,h,xy,pow_succ]
    ring

theorem times_le (b : Bool) (u : Z) : ‖times b u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [tm b u] with z h
  rw [h,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  by_cases hz : z ∈ supportR .bulk
  · rw [coord,Set.indicator_of_mem hz,Real.norm_eq_abs,abs_le]
    obtain ⟨⟨a,c⟩,d,e⟩ := hz
    change z.2 ≤ 1-z.1 at e
    cases b <;> simp [xy] <;> constructor <;> linarith
  · simp [coord,hz]

def boundary (f g : Space) := inner ℝ (edge 0 f) (edge 0 g) +
  inner ℝ (edge 1 f) (edge 1 g) + inner ℝ (edge 2 f) (edge 2 g)
def divcost (f g : Space) :=
  6*inner ℝ (proj 0 f) (proj 0 g) +
  3*(inner ℝ (times false (proj 1 f)) (proj 0 g) + inner ℝ (times false (proj 0 f)) (proj 1 g)
    +inner ℝ (times true (proj 2 f)) (proj 0 g) + inner ℝ (times true (proj 0 f)) (proj 2 g)) -
  (inner ℝ (proj 1 f) (proj 0 g) + inner ℝ (proj 0 f) (proj 1 g) +
    inner ℝ (proj 2 f) (proj 0 g) + inner ℝ (proj 0 f) (proj 2 g))

theorem mon_trace (f : Space) (i j : ℕ) : boundary f (v i j) = divcost f (v i j) := by
  have h := parts1 f (arr (i+1) j)
  have k := parts2 f (arr i (j+1))
  have a := parts1 f (arr i j)
  have b := parts2 f (arr i j)
  simp only [on_left,on_base,inner_zero_right,derX,derY,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one,real_inner_smul_right] at h k
  rw [boundary,divcost,dual,dual,dual,dual,first,second]
  simp only [v,pr0,pr1,pr2,side_eval,show region 0 = .bottom from rfl,
    show region 1 = .diagonal from rfl,show region 2 = .left from rfl]
  rw [show put .bulk (arr i j) = m i j from rfl,(times_m i j).1,(times_m i j).2]
  simp only [real_inner_smul_right]
  unfold m at *
  rw [on_diag i j,inner_add_right] at a b ⊢
  linarith only [h,k,a,b]

theorem trace_div (f g : Space) : boundary f g = divcost f g := by
  have h : ∀ z ∈ core, boundary f z = divcost f z := by
    intro z hz
    obtain ⟨n,hn⟩ := polynomial hz
    clear hz
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,j,_,rfl⟩ := hx
      exact mon_trace f i j
    | zero => simp [boundary,divcost]
    | add x y _ _ hx hy =>
      simp only [boundary,divcost,map_add,inner_add_right] at *
      linarith only [hx,hy]
    | smul c x _ hx =>
      simp only [boundary,divcost,map_smul,real_inner_smul_right] at *
      linear_combination c * hx
  exact closure_minimal (show (core : Set Space) ⊆ {z | boundary f z = divcost f z}
    from fun _ hz => h _ hz)
    (isClosed_eq (by unfold boundary; fun_prop) (by unfold divcost; fun_prop)) (dense g)

theorem trace_bound (f : Space) :
    ‖edge 0 f‖^2 + ‖edge 1 f‖^2 + ‖edge 2 f‖^2 ≤
      14*‖proj 0 f‖^2+4*‖proj 1 f‖^2+4*‖proj 2 f‖^2 := by
  have a (x y : Z) : 2*|inner ℝ x y| ≤ ‖x‖^2+‖y‖^2 := by
    linarith only [abs_real_inner_le_norm x y,sq_nonneg (‖x‖-‖y‖)]
  have b (c : Bool) (x y : Z) : 2*inner ℝ (times c x) y ≤ ‖x‖^2+‖y‖^2 := by
    linarith only [a (times c x) y,le_abs_self (inner ℝ (times c x) y),
      pow_le_pow_left₀ (norm_nonneg _) (times_le c x) 2]
  have d (x y : Z) : -(2*inner ℝ x y) ≤ ‖x‖^2+‖y‖^2 := by
    linarith only [a x y,neg_le_abs (inner ℝ x y)]
  have e := trace_div f f
  simp only [boundary,divcost,real_inner_self_eq_norm_sq] at e
  linarith only [e,b false (proj 1 f) (proj 0 f),b false (proj 0 f) (proj 1 f),
    b true (proj 2 f) (proj 0 f),b true (proj 0 f) (proj 2 f),
    d (proj 1 f) (proj 0 f),d (proj 0 f) (proj 1 f),
    d (proj 2 f) (proj 0 f),d (proj 0 f) (proj 2 f)]
end
end Robin.Simplex
#print axioms Robin.Simplex.trace_bound

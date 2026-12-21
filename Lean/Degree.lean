import Jacobi
/-! The simplex form is triangular on the monomials. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000
theorem parts1 (f : Space) (p : P) :
    inner ℝ (proj 1 f) (put .bulk p) =
      inner ℝ (edge 1 f) (put .diagonal p) - inner ℝ (edge 2 f) (put .left p) -
      inner ℝ (proj 0 f) (put .bulk (ds p)) := by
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
  rw [real_inner_comm (proj 0 f),real_inner_comm (proj 1 f),real_inner_comm (edge 1 f),
    real_inner_comm (edge 2 f)] at h
  linarith only [h]


theorem parts2 (f : Space) (p : P) :
    inner ℝ (proj 2 f) (put .bulk p) =
      inner ℝ (edge 1 f) (put .diagonal p) - inner ℝ (edge 0 f) (put .bottom p) -
      inner ℝ (proj 0 f) (put .bulk (dt p)) := by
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
  rw [real_inner_comm (proj 0 f),real_inner_comm (proj 2 f),real_inner_comm (edge 1 f),
    real_inner_comm (edge 0 f)] at h
  linarith only [h]



theorem derX (i j : ℕ) : put .bulk (ds (arr i j)) = (i:ℝ) • m (i-1) j := by
  apply Lp.ext
  filter_upwards [ae .bulk (ds (arr i j)),Lp.coeFn_smul (i:ℝ) (m (i-1) j),
      m_ae (i-1) j] with z h e k
  rw [h,e,Pi.smul_apply,k,smul_eq_mul]
  have t := partial_s (arr i j) z.1 z.2
  simp only [poly_arr] at t
  have l := t.unique ((hasDerivAt_pow i z.1).mul_const (z.2^j))
  by_cases hz : z ∈ supportR .bulk <;> simp [extR,hz,atR,l,mul_assoc]

theorem derY (i j : ℕ) : put .bulk (dt (arr i j)) = (j:ℝ) • m i (j-1) := by
  apply Lp.ext
  filter_upwards [ae .bulk (dt (arr i j)),Lp.coeFn_smul (j:ℝ) (m i (j-1)),
      m_ae i (j-1)] with z h e k
  rw [h,e,Pi.smul_apply,k,smul_eq_mul]
  have t : HasDerivAt (fun y => z.1^i * y^j) (poly (dt (arr i j)) z.1 z.2) z.2 := by
    simp_rw [←poly_arr i j]
    exact partial_t _ _ _
  have l := t.unique ((hasDerivAt_pow j z.2).const_mul (z.1^i))
  by_cases hz : z ∈ supportR .bulk <;> simp [extR,hz,atR,l,mul_left_comm]

theorem on_left (i j : ℕ) : put .left (arr (i+1) j) = 0 := by
  apply Lp.ext
  filter_upwards [ae .left (arr (i+1) j),Lp.coeFn_zero ℝ 2 μ] with z h e
  rw [h,e]
  by_cases hz : z ∈ supportR .left <;> simp [extR,hz,atR,poly_arr]

theorem on_base (i j : ℕ) : put .bottom (arr i (j+1)) = 0 := by
  apply Lp.ext
  filter_upwards [ae .bottom (arr i (j+1)),Lp.coeFn_zero ℝ 2 μ] with z h e
  rw [h,e]
  by_cases hz : z ∈ supportR .bottom <;> simp [extR,hz,atR,poly_arr]

theorem on_diag (i j : ℕ) : put .diagonal (arr i j) =
    put .diagonal (arr (i+1) j) + put .diagonal (arr i (j+1)) := by
  apply Lp.ext
  filter_upwards [ae .diagonal (arr i j),Lp.coeFn_add (put .diagonal (arr (i+1) j))
    (put .diagonal (arr i (j+1))),ae .diagonal (arr (i+1) j),ae .diagonal (arr i (j+1))]
    with z h e a b
  rw [h,e,Pi.add_apply,a,b]
  by_cases hz : z ∈ supportR .diagonal <;> simp [extR,hz,atR,poly_arr,pow_succ]
  ring

def ip (f g : Space) := inner ℝ (proj 0 f) (proj 0 g)
def cost (n : ℕ) := (n:ℝ)*(n+2)
theorem triangular (f : Space) (i j : ℕ) : Q f (v i j) =
    cost (i+j) * ip f (v i j) -
    (i:ℝ)^2 * ip f (v (i-1) j) - (j:ℝ)^2 * ip f (v i (j-1)) := by
  have a : (i:ℝ) * inner ℝ (edge 2 f) (put .left (arr i j)) = 0 := by
    cases i <;> simp [on_left]
  have b : (j:ℝ) * inner ℝ (edge 0 f) (put .bottom (arr i j)) = 0 := by
    cases j <;> simp [on_base]
  rw [rewriteQ,first,second,radial_times,radial_times]
  simp only [ite_true,Bool.false_eq_true,ite_false,real_inner_smul_right,m,parts1,parts2,
    derX,derY,Nat.add_sub_cancel,on_left,on_base,inner_zero_right,ip,v,pr0,cost,
    Nat.cast_add,Nat.cast_one]
  rw [on_diag i j,inner_add_right]
  linarith only [a,b]

end
end Robin.Simplex
#print axioms Robin.Simplex.triangular

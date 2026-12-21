import Weighted
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 400000

def arr (i : ℕ) : ℕ → P
  | 0 => xp i
  | j+1 => Y (arr i j)
theorem poly_arr (i j : ℕ) (x y : ℝ) : poly (arr i j) x y = x^i*y^j := by
  induction j with
  | zero => simp [arr,power]
  | succ j ih => rw [arr,timesY,ih,pow_succ];ring
def v (i j : ℕ) := embed (arr i j)
def m (i j : ℕ) := put .bulk (arr i j)

theorem m_ae (i j : ℕ) : ∀ᵐ z ∂μ, m i j z =
    (supportR .bulk).indicator (fun x => x.1^i*x.2^j) z := by
  filter_upwards [ae .bulk (arr i j)] with z h
  rw [m,h]
  simp only [extR,atR,poly_arr]

theorem first (i j : ℕ) : times false (proj 1 (v i j)) = (i:ℝ) • m i j := by
  apply Lp.ext
  rw [v,pr1]
  filter_upwards [tm false (put .bulk (ds (arr i j))),ae .bulk (ds (arr i j)),
    Lp.coeFn_smul (i:ℝ) (m i j),m_ae i j] with z h k a e
  rw [h,k,a,Pi.smul_apply,e,smul_eq_mul]
  by_cases hz : z ∈ supportR .bulk
  · have t := partial_s (arr i j) z.1 z.2
    simp only [poly_arr] at t
    have l := t.unique ((hasDerivAt_pow i z.1).mul_const (z.2^j))
    simp only [coord,extR,Set.indicator_of_mem hz,atR,l,xy,Bool.false_eq_true,ite_false]
    cases i <;> simp [pow_succ]; ring
  · simp [extR,hz]

theorem second (i j : ℕ) : times true (proj 2 (v i j)) = (j:ℝ) • m i j := by
  apply Lp.ext
  rw [v,pr2]
  filter_upwards [tm true (put .bulk (dt (arr i j))),ae .bulk (dt (arr i j)),
    Lp.coeFn_smul (j:ℝ) (m i j),m_ae i j] with z h k a e
  rw [h,k,a,Pi.smul_apply,e,smul_eq_mul]
  by_cases hz : z ∈ supportR .bulk
  · have t : HasDerivAt (fun y => z.1^i * y^j) (poly (dt (arr i j)) z.1 z.2) z.2 := by
      simp_rw [←poly_arr i j]
      exact partial_t _ _ _
    have l := t.unique ((hasDerivAt_pow j z.2).const_mul (z.1^i))
    simp only [coord,extR,Set.indicator_of_mem hz,atR,l,xy,ite_true]
    cases j <;> simp [pow_succ]; ring
  · simp [extR,hz]

theorem radial_times (b : Bool) (i j : ℕ) : times b (radial (v i j)) =
    ((i:ℝ)+j) • (if b then m i (j+1) else m (i+1) j) := by
  rw [radial,first,second,←add_smul]
  apply Lp.ext
  filter_upwards [tm b (((i:ℝ)+j) • m i j),
    Lp.coeFn_smul ((i:ℝ)+j) (m i j),m_ae i j,m_ae i (j+1),m_ae (i+1) j,
    Lp.coeFn_smul ((i:ℝ)+j) (if b then m i (j+1) else m (i+1) j)] with z h k l a c e
  rw [h,k,e,Pi.smul_apply,Pi.smul_apply,l]
  by_cases hz : z ∈ supportR .bulk
  · cases b <;> simp [coord,hz,xy,a,c,pow_succ] <;> ring
  · cases b <;> simp [hz,a,c]

end
end Robin.Simplex
#print axioms Robin.Simplex.radial_times

import Statement
import SectionLine
/-! Exact horizontal sections of the simplex and their vertical averages.
Use relative height t and fractional width z, including the apex. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
open Robin.Simplex Robin.Tri Robin.LocalPair

def atZ (t z : ℝ) : Pt := ((1-t)*z,t)
def rowF (u : Pt → ℝ) (t z : ℝ) := u (atZ t z)
def meanF (u : Pt → ℝ) (t : ℝ) := J (rowF u t)
def derivF (a b : Pt → ℝ) (t : ℝ) := J (fun z => rowF b t z - z*rowF a t z)

theorem rc {u : Pt → ℝ} (hu : Continuous u) (t : ℝ) : Continuous (rowF u t) := by
  unfold rowF atZ
  fun_prop

structure Data (u a b : Pt → ℝ) : Prop where
  cu : Continuous u
  ca : Continuous a
  cb : Continuous b
  hor : ∀ t, Line (rowF u t) (fun z => (1-t)*rowF a t z)
  vert : Line (meanF u) (derivF a b)

variable {u a b w c d : Pt → ℝ}

theorem Data.add (h : Data u a b) (k : Data w c d) : Data (u+w) (a+c) (b+d) := by
  refine ⟨h.cu.add k.cu,h.ca.add k.ca,h.cb.add k.cb,fun t => ?_,?_⟩
  · convert (h.hor t).add (k.hor t) using 1
    · rfl
    · ext z; simp [rowF,mul_add]
  · have e : meanF (u+w) = fun t => meanF u t + meanF w t :=
      funext fun t => plus (rc h.cu t) (rc k.cu t)
    have g : derivF (a+c) (b+d) = fun t => derivF a b t + derivF c d t := by
      ext t
      unfold derivF
      rw [←plus (f:=fun z => rowF b t z-z*rowF a t z)
        (g:=fun z => rowF d t z-z*rowF c t z)
        ((rc h.cb t).sub (continuous_id.mul (rc h.ca t)))
        ((rc k.cb t).sub (continuous_id.mul (rc k.ca t)))]
      congr 1
      ext z
      simp only [rowF,Pi.add_apply]
      ring
    rw [e,g]
    exact h.vert.add k.vert

theorem Data.scale (h : Data u a b) (r : ℝ) : Data (r • u) (r • a) (r • b) := by
  refine ⟨continuous_const.smul h.cu,continuous_const.smul h.ca,continuous_const.smul h.cb,
    fun t => ?_,?_⟩
  · convert (h.hor t).scale r using 1
    · rfl
    · ext z; simp [rowF,smul_eq_mul,mul_left_comm]
  · have e : meanF (r • u) = fun t => r * meanF u t :=
      funext fun t => scal r (rowF u t)
    have g : derivF (r • a) (r • b) = fun t => r * derivF a b t := by
      ext t
      unfold derivF
      rw [←scal]
      congr 1
      ext z
      simp only [rowF,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e,g]
    exact h.vert.scale r

def mon (i j : ℕ) (z : Pt) := z.1^i*z.2^j
def ma (i j : ℕ) (z : Pt) := poly (ds (arr i j)) z.1 z.2
def mb (i j : ℕ) (z : Pt) := poly (dt (arr i j)) z.1 z.2

theorem mon_h (i j : ℕ) (t : ℝ) :
    Line (rowF (mon i j) t) (fun z => (1-t)*rowF (ma i j) t z) := by
  refine ⟨⟨(Polynomial.C (1-t)*Polynomial.X)^i*Polynomial.C (t^j),
    fun z => by simp [rowF,mon,atZ]⟩,fun z => ?_⟩
  have h := partial_s (arr i j) ((1-t)*z) t
  simp only [poly_arr] at h
  have e : HasDerivAt (fun y => (1-t)*y) (1-t) z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (1-t)
  rw [mul_comm]
  exact h.comp z e

theorem mon_diag (i j : ℕ) (t z : ℝ) :
    HasDerivAt (fun y => rowF (mon i j) y z)
      (rowF (mb i j) t z - z*rowF (ma i j) t z) t := by
  let x := (1-t)*z
  have ha := partial_s (arr i j) x t
  simp only [poly_arr] at ha
  have hb : HasDerivAt (fun y => x^i*y^j) (poly (dt (arr i j)) x t) t := by
    simp_rw [←poly_arr i j]
    exact partial_t _ _ _
  have ea := ha.unique ((hasDerivAt_pow i x).mul_const (t^j))
  have eb := hb.unique ((hasDerivAt_pow j t).const_mul (x^i))
  have ex := (((hasDerivAt_id' t).const_sub 1).mul_const z).pow i
  change HasDerivAt (fun y => ((1-y)*z)^i*y^j)
    (poly (dt (arr i j)) x t - z*poly (ds (arr i j)) x t) t
  rw [ea,eb]
  convert ex.mul (hasDerivAt_pow j t) using 1
  unfold x
  simp only [Pi.pow_apply]
  ring

theorem mon_data (i j : ℕ) : Data (mon i j) (ma i j) (mb i j) := by
  refine ⟨by unfold mon; fun_prop,poly_cont _,poly_cont _,mon_h i j,?_⟩
  let p : Polynomial ℝ := (1-Polynomial.X)^i*Polynomial.X^j
  have eq (t z : ℝ) : rowF (mon i j) t z = z^i*p.eval t := by
    simp [p,rowF,mon,atZ,mul_pow]
    ring
  let k := J (fun z => z^i)
  have m : meanF (mon i j) = fun t => k*p.eval t := by
    ext t
    unfold meanF
    have e : rowF (mon i j) t = fun z => p.eval t*z^i := by ext z; rw [eq,mul_comm]
    rw [e,scal,mul_comm]
  rw [m]
  refine ⟨⟨Polynomial.C k*p,fun t => by simp⟩,fun t => ?_⟩
  have e : (fun z => rowF (mb i j) t z - z*rowF (ma i j) t z) =
      fun z => p.derivative.eval t*z^i := by
    ext z
    have d := mon_diag i j t z
    simp_rw [eq] at d
    rw [mul_comm (p.derivative.eval t)]
    exact d.unique ((p.hasDerivAt t).const_mul _)
  rw [derivF,e,scal,mul_comm]
  exact (p.hasDerivAt t).const_mul k
end
end Robin.Section

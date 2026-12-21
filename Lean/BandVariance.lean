import BandIntegral
/-! The weighted line estimate on an arbitrary reference height interval.
The affine weight 1-t vanishes at the final endpoint of the last band. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
open Robin.Simplex Robin.Tri Robin.LocalPair

def T (i : Fin 4) (f : ℝ → ℝ) := ∫ t in left i..right i, f t
variable {m d f g : ℝ → ℝ}
theorem tp (i : Fin 4) (hf : Continuous f) (hg : Continuous g) :
    T i (fun t => f t + g t) = T i f + T i g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
theorem tmn (i : Fin 4) (hf : Continuous f) (hg : Continuous g) :
    T i (fun t => f t - g t) = T i f - T i g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
theorem ts (i : Fin 4) (k : ℝ) (f : ℝ → ℝ) :
    T i (fun t => k*f t) = k * T i f := intervalIntegral.integral_const_mul _ _

theorem rescale (i : Fin 4) (f : ℝ → ℝ) :
    T i f = (right i-left i)*J (fun x => f (left i+(right i-left i)*x)) := by
  have g := smul_integral_comp_add_mul f (a:=0) (b:=1) (right i-left i) (left i)
  simpa only [mul_zero,mul_one,add_zero,add_sub_cancel,add_sub_cancel_left,
    smul_eq_mul,T,J] using g.symm

theorem weightArea (i : Fin 4) : T i (fun t => 1-t) = area i := by
  rw [rescale]
  have e : (fun x => 1-(left i+(right i-left i)*x)) =
      fun x => (1-left i)-(right i-left i)*x := by ext; ring
  rw [e,minus,konst,scal]
  · have h : J (fun x => x) = 1/2 := by
      have h := ipower 1 1
      norm_num [J] at h ⊢
      exact h
    rw [h,area]
    ring
  all_goals fun_prop

theorem vzero (i : Fin 4) (h : Line m d) (hz : T i (fun t => (1-t)*m t) = 0) :
    9.85*T i (fun t => (1-t)*(m t)^2) ≤
      (right i-left i)^2 * T i (fun t => (1-t)*(d t)^2) := by
  obtain ⟨_,hlt,hr⟩ := spanCuts i
  let l := left i
  let q := right i-left i
  have hq : 0 < q := sub_pos.mpr hlt
  have e (x : ℝ) : 1-(left i+(right i-left i)*x) = 1-l+(-q)*x := by
    unfold l q
    ring
  rw [rescale] at hz
  simp_rw [e] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left hq.ne'
  have hw := (h.affine l q).weight (1-l) (-q) (by unfold l; linarith)
    (by unfold q l;linarith) hz'
  have id : (fun x => (1-l+ -q*x)*(q*d (l+q*x))^2) =
      (fun x => q^2*((1-l+ -q*x)*(d (l+q*x))^2)) := by ext; ring
  rw [id,scal] at hw
  rw [rescale,rescale i (fun t => (1-t)*(d t)^2)]
  simp_rw [e]
  change 9.85*(q*J (fun x => (1-l+ -q*x)*(m (l+q*x))^2)) ≤
    q^2*(q*J (fun x => (1-l+ -q*x)*(d (l+q*x))^2))
  linarith only [mul_le_mul_of_nonneg_left hw hq.le]

theorem vbound (i : Fin 4) (h : Line m d) :
    T i (fun t => (1-t)*(m t)^2) - (T i (fun t => (1-t)*m t))^2/area i ≤
      ((right i-left i)^2*(20/197)) * T i (fun t => (1-t)*(d t)^2) := by
  let M := T i (fun t => (1-t)*m t)
  let k := M / area i
  have hm := h.ct
  have hk : k * area i = M := div_mul_cancel₀ _ (area_pos i).ne'
  have hz : T i (fun t => (1-t)*(m t-k)) = 0 := by
    have e : (fun t => (1-t)*(m t-k)) = fun t => (1-t)*m t-k*(1-t) := by ext; ring
    rw [e,tmn,ts,weightArea,hk]
    · exact sub_self _
    all_goals fun_prop
  have hh := vzero i (h.shift k) hz
  have e : (fun t => (1-t)*(m t-k)^2) =
      fun t => (1-t)*(m t)^2 - (2*k)*((1-t)*m t)+ k^2*(1-t) := by ext; ring
  rw [e,tp,tmn,ts,ts,weightArea] at hh
  · have ha : M^2/area i = k*M := by unfold k; ring
    change T i (fun t => (1-t)*(m t)^2) - M^2/area i ≤ _
    rw [ha]
    unfold M at *
    linarith only [hh,congrArg (fun x => k*x) hk]
  all_goals fun_prop

theorem combine (hf : Continuous f) : ∑ i, T i f = J f := by
  have e (l q r : ℝ) := integral_add_adjacent_intervals (hf.intervalIntegrable l q (μ:=MeasureTheory.volume))
      (hf.intervalIntegrable q r)
  simp only [Fin.sum_univ_four,T,left,right,J]
  norm_num
  rw [e,e,e]
end
end Robin.Section

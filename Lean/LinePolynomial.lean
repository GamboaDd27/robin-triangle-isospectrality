import AffineWeight
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! Construct the primitive quotient, including the band touching the apex. -/
namespace Robin.Line
open Set Polynomial intervalIntegral
noncomputable section
set_option maxHeartbeats 3000000

theorem evcont (p : Polynomial ℝ) : Continuous (fun x => p.eval x) :=
  continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt

theorem antiderivative (p : Polynomial ℝ) :
    ∃ F : Polynomial ℝ, F.eval 0 = 0 ∧ ∀ x, HasDerivAt (fun t => F.eval t) (p.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP,eP⟩ := hp
    obtain ⟨R,hR,eR⟩ := hq
    refine ⟨P+R,by simp [hP,hR],fun x => ?_⟩
    simp only [eval_add]
    exact (eP x).add (eR x)
  | monomial n a =>
    refine ⟨monomial (n+1) (a/(n+1:ℝ)),by simp,fun x => ?_⟩
    simp only [eval_monomial]
    have h := (hasDerivAt_pow (n+1) x).const_mul (a/(n+1:ℝ))
    convert h using 1
    push_cast
    field_simp

theorem polynomial_line (p : Polynomial ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ a+b)
    (mean : (∫ x in (0:ℝ)..1, (a+b*x)*p.eval x) = 0) :
    9.85*(∫ x in (0:ℝ)..1, (a+b*x)*(p.eval x)^2) ≤
      ∫ x in (0:ℝ)..1, (a+b*x)*(p.derivative.eval x)^2 := by
  let w (x : ℝ) := a+b*x
  have dw (x : ℝ) : HasDerivAt w b x := by
    have h := ((hasDerivAt_id' x).const_mul b).const_add a
    rw [mul_one] at h
    exact h
  have cw : Continuous w := by unfold w; fun_prop
  have pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ w x := by
    unfold w
    nlinarith [mul_nonneg hx.1 hb,mul_nonneg ha.le (sub_nonneg.mpr hx.2)]
  obtain ⟨F,h0,hF⟩ := antiderivative ((C a+C b*X)*p)
  simp only [eval_mul,eval_add,eval_C,eval_X] at hF
  have h1 : F.eval 1 = 0 := by
    have e := integral_eq_sub_of_hasDerivAt (f := fun x => F.eval x)
      (f' := fun x => w x*p.eval x) (a := (0:ℝ)) (b := 1)
      (fun x _ => hF x) ((cw.mul (evcont p)).intervalIntegrable _ _)
    change (∫ x in (0:ℝ)..1, w x*p.eval x) = 0 at mean
    rw [mean,h0,sub_zero] at e
    exact e.symm
  rcases hb.eq_or_lt with hz|hp
  · obtain ⟨G,e⟩ := dvd_iff_isRoot.mpr (show F.IsRoot 1 from h1)
    have b0 : b ≠ 0 := by linarith
    have G0 : G.eval 0 = 0 := by simpa [e] using h0
    have rel (x : ℝ) : w x*p.eval x = G.eval x+(x-1)*G.derivative.eval x := by
      have t := hF x
      simp only [e,eval_mul,eval_sub,eval_X,eval_C] at t
      simpa only [one_mul] using t.unique (((hasDerivAt_id' x).sub_const 1).mul (G.hasDerivAt x))
    have G1 : G.eval 1 = 0 := by
      have t := rel 1
      simp [w,←hz] at t
      exact t.symm
    refine weighted w (fun x => G.eval x / b) (fun x => G.derivative.eval x / b)
      (fun x => p.eval x) (fun x => p.derivative.eval x) b pos (fun x _ => dw x)
      (fun x _ => (G.hasDerivAt x).div_const b) (fun x _ => p.hasDerivAt x)
      ((evcont G.derivative).div_const _).continuousOn (evcont p.derivative).continuousOn
      ?_ (by rw [G0,zero_div]) (by rw [G1,zero_div])
    intro x _
    rw [mul_sub,rel,show w x = (x-1)*b by unfold w; nlinarith]
    field_simp
    ring
  · have pw (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : w x ≠ 0 := by
      unfold w
      rcases le_total 0 b with h|h
      · linarith [mul_nonneg h hx.1]
      · linarith [mul_le_mul_of_nonpos_left hx.2 h]
    let r (x : ℝ) := (w x*p.eval x*w x - F.eval x*b)/w x^2
    refine weighted w (fun x => F.eval x / w x) r
      (fun x => p.eval x) (fun x => p.derivative.eval x) b pos (fun x _ => dw x)
      (fun x hx => (hF x).div (dw x) (pw x hx)) (fun x _ => p.hasDerivAt x)
      ?_ (evcont p.derivative).continuousOn ?_ (by rw [h0,zero_div]) (by rw [h1,zero_div])
    · exact (((cw.mul (evcont p)).mul cw).sub ((evcont F).mul continuous_const)).continuousOn.div
        (cw.pow 2).continuousOn (fun x hx => pow_ne_zero _ (pw x hx))
    · intro x hx
      have := pw x hx
      unfold r
      field_simp
      ring
end
end Robin.Line
#print axioms Robin.Line.polynomial_line

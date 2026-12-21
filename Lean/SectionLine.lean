import LinePolynomial
import Endpoints
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! A polynomial with its actual derivative. Integration is on the unit interval. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000

def J (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x
variable {f g a b : ℝ → ℝ}

theorem plus (hf : Continuous f) (hg : Continuous g) :
    J (fun x => f x + g x) = J f + J g :=
  integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem minus (hf : Continuous f) (hg : Continuous g) :
    J (fun x => f x - g x) = J f - J g :=
  integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem scal (k : ℝ) (f : ℝ → ℝ) : J (fun x => k*f x) = k * J f :=
  integral_const_mul _ _

theorem konst (k : ℝ) : J (fun _ => k) = k := by simp [J]
theorem pos (h : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) : 0 ≤ J f :=
  intervalIntegral.integral_nonneg zero_le_one h

theorem mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) : J f ≤ J g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

@[fun_prop] theorem jcts {p : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry p)) :
    Continuous (fun x => J (p x)) :=
  continuous_parametric_intervalIntegral_of_continuous' h 0 1

structure Line (f a : ℝ → ℝ) : Prop where
  polynomial : ∃ p : Polynomial ℝ, ∀ x, f x = p.eval x
  deriv : ∀ x, HasDerivAt f (a x) x

theorem Line.ct (h : Line f a) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt
theorem Line.eq (h : Line f a) :
    ∃ p : Polynomial ℝ, f = (fun x => p.eval x) ∧ a = (fun x => p.derivative.eval x) := by
  obtain ⟨p,hp⟩ := h.polynomial
  have e := funext hp
  refine ⟨p,e,funext fun x => ?_⟩
  exact (show HasDerivAt (fun x => p.eval x) (a x) x from e ▸ h.deriv x).unique (p.hasDerivAt x)

theorem Line.dt (h : Line f a) : Continuous a := by
  obtain ⟨p,_,rfl⟩ := h.eq
  exact evcont _

theorem Line.add (hf : Line f a) (hg : Line g b) :
    Line (fun x => f x + g x) (fun x => a x + b x) := by
  obtain ⟨p,hp⟩ := hf.polynomial
  obtain ⟨q,hq⟩ := hg.polynomial
  exact ⟨⟨p+q,fun x => by simp [hp,hq]⟩,fun x => (hf.deriv x).add (hg.deriv x)⟩

theorem Line.scale (hf : Line f a) (k : ℝ) :
    Line (fun x => k*f x) (fun x => k*a x) := by
  obtain ⟨p,hp⟩ := hf.polynomial
  exact ⟨⟨Polynomial.C k*p,fun x => by simp [hp]⟩,fun x => (hf.deriv x).const_mul k⟩

theorem Line.shift (hf : Line f a) (k : ℝ) : Line (fun x => f x - k) a := by
  obtain ⟨p,hp⟩ := hf.polynomial
  exact ⟨⟨p-Polynomial.C k,fun x => by simp [hp]⟩,fun x => (hf.deriv x).sub_const k⟩

theorem Line.affine (hf : Line f a) (l d : ℝ) :
    Line (fun x => f (l+d*x)) (fun x => d*a (l+d*x)) := by
  obtain ⟨p,hp⟩ := hf.polynomial
  refine ⟨⟨p.comp (Polynomial.C l+Polynomial.C d*Polynomial.X),fun x => by
    simp [hp,Polynomial.eval_comp]⟩,fun x => ?_⟩
  have hd : HasDerivAt (fun y => l+d*y) d x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul d).const_add l)
  rw [mul_comm]
  exact (hf.deriv _).comp x hd

theorem Line.weight (hf : Line f a) (u v : ℝ) (hu : 0 < u) (hv : 0 ≤ u+v)
    (hm : J (fun x => (u+v*x)*f x) = 0) :
    9.85*J (fun x => (u+v*x)*(f x)^2) ≤ J (fun x => (u+v*x)*(a x)^2) := by
  obtain ⟨p,rfl,rfl⟩ := hf.eq
  exact polynomial_line p u v hu hv hm

theorem Line.variance (hf : Line f a) :
    9.85 * (J (fun x => f x ^ 2) - (J f)^2) ≤ J (fun x => a x ^ 2) := by
  have hm : J (fun x => (1+0*x)*(f x-J f)) = 0 := by
    simp only [zero_mul,add_zero,one_mul]
    rw [minus hf.ct (continuous_const (y := J f)),konst,sub_self]
  have e := (hf.shift (J f)).weight 1 0 one_pos (by norm_num) hm
  simp only [zero_mul,add_zero,one_mul] at e
  have h : J (fun x => (f x-J f)^2) = J (fun x => f x^2) - (J f)^2 := by
    have id : (fun x => (f x-J f)^2) =
        (fun x => (f x^2-2*J f*f x)+(J f)^2) := by ext; ring
    have hc := hf.ct
    rw [id,plus,minus,scal,konst]
    · ring
    all_goals fun_prop
  rwa [h] at e
end
end Robin.Section

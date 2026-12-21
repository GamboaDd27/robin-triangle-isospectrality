import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Green
/-! Lebesgue realization. Interior functions are extended by zero from the
closed unit simplex. Parametrized traces are constant in the second
coordinate of the unit square and zero outside that square. -/
namespace Robin.Simplex
open MeasureTheory Set Robin.Poly Region
noncomputable section
set_option maxHeartbeats 3500000
abbrev Pt := ℝ × ℝ
abbrev μ : Measure Pt := (MeasureTheory.volume : Measure ℝ).prod MeasureTheory.volume
abbrev Z := Lp ℝ 2 μ

def top : Region → ℝ → ℝ
  | .bulk => fun x => 1-x
  | _ => fun _ => 1

def supportR (r : Region) : Set Pt := {x | x.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc 0 (top r x.1)}
def atR (r : Region) (u : P) : Pt → ℝ :=
  match r with
  | bulk => fun x => poly u x.1 x.2
  | bottom => fun x => poly u x.1 0
  | Region.diagonal => fun x => poly u x.1 (1-x.1)
  | left => fun x => poly u 0 x.1

theorem compact (r : Region) : IsCompact (supportR r) := by
  have c : Continuous (top r) := by cases r <;> simp [top] <;> fun_prop
  apply (isCompact_Icc.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)) :
    IsCompact ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1))).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (c.comp continuous_fst)))
  · rintro ⟨x,y⟩ ⟨hx,hy,h⟩
    refine ⟨hx,hy,h.trans ?_⟩
    cases r <;> simp [top,hx.1]

theorem poly_cont (p : P) : Continuous (fun z : Pt => poly p z.1 z.2) := by
  unfold poly
  induction terms p with
  | nil => exact continuous_const
  | cons a l ih =>
    exact Continuous.add (f := fun z : Pt => unitTerm a z.1 z.2) (by unfold unitTerm; fun_prop) ih

theorem cts (r : Region) (p : P) : Continuous (atR r p) := by
  have h := poly_cont p
  cases r with
  | bulk => exact h
  | bottom => exact h.comp (show Continuous (fun z : Pt => (z.1,(0:ℝ))) by fun_prop)
  | diagonal => exact h.comp (show Continuous (fun z : Pt => (z.1,1-z.1)) by fun_prop)
  | left => exact h.comp (show Continuous (fun z : Pt => ((0:ℝ),z.1)) by fun_prop)

def extR (r : Region) (p : P) := (supportR r).indicator (atR r p)
theorem lp (r : Region) (p : P) : MemLp (extR r p) 2 μ := by
  have h := (compact r).measurableSet
  apply (memLp_two_iff_integrable_sq ((cts r p).aestronglyMeasurable.indicator h)).mpr
  have eq : (fun z => ((supportR r).indicator (atR r p) z)^2) =
      (supportR r).indicator (fun z => (atR r p z)^2) := by
    ext z
    by_cases e : z ∈ supportR r <;> simp [e]
  rw [eq,integrable_indicator_iff h]
  exact ((cts r p).pow 2).continuousOn.integrableOn_compact (compact r)

def put (r : Region) (p : P) : Z := (lp r p).toLp _
theorem ae (r : Region) (p : P) : ⇑(put r p) =ᵐ[μ] extR r p :=
  (lp r p).coeFn_toLp

theorem slice (r : Region) (f : Pt → ℝ) (hf : Continuous f) :
    (∫ z, (supportR r).indicator f z ∂μ) =
      ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..top r x, f (x,y) := by
  have h : Integrable ((supportR r).indicator f) μ :=
    (integrable_indicator_iff (compact r).measurableSet).mpr
      (hf.continuousOn.integrableOn_compact (compact r))
  rw [integral_prod _ h,intervalIntegral.integral_of_le zero_le_one,
    ←integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · have he : (fun y => (supportR r).indicator f (x,y)) =
        (Icc (0:ℝ) (top r x)).indicator (fun y => f (x,y)) := by
      ext y
      simp only [indicator,supportR,mem_ofPred_eq,hx,true_and]
    have h0 : 0 ≤ top r x := by cases r <;> simp [top,hx.2]
    rw [he,integral_indicator measurableSet_Icc,indicator_of_mem hx,
      intervalIntegral.integral_of_le h0,integral_Icc_eq_integral_Ioc]
  · simp only [indicator,supportR,mem_ofPred_eq,hx,false_and,ite_false,integral_zero]

theorem pairing (r : Region) (p q : P) :
    inner ℝ (put r p) (put r q) = moment r p q := by
  rw [MeasureTheory.L2.inner_def]
  have h : (fun z => inner ℝ (put r p z) (put r q z)) =ᵐ[μ]
      (supportR r).indicator (fun z => atR r p z * atR r q z) := by
    filter_upwards [ae r p,ae r q] with z h₁ h₂
    rw [Real.inner_apply,h₁,h₂]
    by_cases hz : z ∈ supportR r <;> simp [extR,hz]
  rw [integral_congr_ae h,slice r (fun z => atR r p z * atR r q z) ((cts r p).mul (cts r q))]
  cases r <;> simp [top,atR,moment,probe]
end
end Robin.Simplex
#print axioms Robin.Simplex.pairing

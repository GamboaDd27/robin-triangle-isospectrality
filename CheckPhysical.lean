import MassBasis
import Lean.Util.CollectAxioms

/-! Regression tests, run outside the proof modules. Keep the intended
statements explicit so that a weaker replacement fails to elaborate. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri Robin.LocalPair MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3000000

example (v : Interior) : v ∈ hOne ↔ DistributionalJet v :=
  mem_iff_distributionalJet v

variable {p : V} (hp : Chart p) {α : ℝ}

-- Check the edge weights against the Cartesian velocities, including
-- the diagonal. The product topology on Pt uses the max norm.
example (i : Fin 3) (s : ℝ) :
    ∃ d : Pt, HasDerivAt (point p i) d s ∧ d.1^2 + d.2^2 = sideSq p i := by
  have a := hasDerivAt_id' s
  fin_cases i
  · refine ⟨(p 0,0),?_,by simp [sideSq]⟩
    unfold point
    simpa [affine,arc] using (a.const_mul (p 0)).prodMk (hasDerivAt_const s (0:ℝ))
  · refine ⟨(p 0-p 2,-p 1),?_,by simp [sideSq]⟩
    unfold point
    have b := a.const_sub 1
    simpa [affine,arc,sub_eq_add_neg] using
      ((a.const_mul (p 0)).add (b.const_mul (p 2))).prodMk (b.const_mul (p 1))
  · refine ⟨(p 2,p 1),?_,by simp [sideSq]⟩
    unfold point
    simpa [affine,arc] using (a.const_mul (p 2)).prodMk (a.const_mul (p 1))

-- Check the area in the pair theorem against Lebesgue measure.
example (h : Chart p) : μ.real (triangle p) = Sobolev.area p := by
  have a := change_int (chartMap h) ((triangle p).indicator (fun _ => (1:ℝ)))
  have e : (fun z => (triangle p).indicator (fun _ => (1:ℝ)) (chartMap h z)) =
      delta.indicator (fun _ => (1:ℝ)) := by
    ext z
    have m : chartMap h z ∈ triangle p ↔ z ∈ delta := by
      change back p (chartMap h z) ∈ delta ↔ z ∈ delta
      rw [chart_apply,undo h]
    by_cases t : z ∈ delta <;> simp [m,t]
  rw [e,integral_indicator (triangle_open p).measurableSet,setIntegral_const,
    smul_eq_mul,mul_one,chart_weight] at a
  have b : (∫ z, delta.indicator (fun _ => (1:ℝ)) z ∂μ) = 1/2 := by
    rw [integral_congr_ae (indicator_ae_eq_of_ae_eq_set delta_ae),
        slice .bulk _ continuous_const]
    simp [Simplex.top]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _)]
    have d (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
      norm_num
    have val := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => y ^ 2 / 2) (f' := fun x : ℝ => x)
      (a := 0) (b := 1) (fun x _ => d x) (continuous_id'.intervalIntegrable _ _)
    norm_num [val]
  rw [b] at a
  have hx : 0 < p 0 * p 1 := jp h
  rw [Sobolev.area]
  have k := congrArg (fun t : ℝ => p 0 * p 1 * t) a
  rw [← mul_assoc,mul_inv_cancel₀ hx.ne',one_mul] at k
  linarith

-- Give the raw-function interpretation using only restricted measures.
example (f x y : Pt → ℝ) :
    (MemLp f 2 (μ.restrict (triangle p)) ∧ MemLp x 2 (μ.restrict (triangle p)) ∧
     MemLp y 2 (μ.restrict (triangle p)) ∧
     ∀ φ : Pt → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ triangle p →
       ∀ e : Pt, (∫ z in triangle p, (e.1*x z + e.2*y z)*φ z ∂μ) =
         -(∫ z in triangle p, f z * fderiv ℝ φ z e ∂μ)) ↔
      ∃! u : W hp, ⇑u.val.1 =ᵐ[μ.restrict (triangle p)] f ∧
        ⇑u.val.2.1 =ᵐ[μ.restrict (triangle p)] x ∧
        ⇑u.val.2.2 =ᵐ[μ.restrict (triangle p)] y :=
  represents_iff hp f x y

example (a : ℝ) (k : ℕ) : eigen hp a k =
    sInf {L | ∃ U : (Fin (k+1) → ℝ) →ₗ[ℝ] W hp, ∀ c,
      massPair hp (U c) (U c) = ∑ i, (c i)^2 ∧
      form hp a (U c) (U c) ≤ L * massPair hp (U c) (U c)} := rfl

-- Check the domain against the integration by parts definition itself.
example (v : Interior) : v ∈ domain hp ↔
    (∀ᵐ z ∂μ, z ∉ triangle p → v.1 z = 0) ∧
    (∀ e : Pt, ∀ᵐ z ∂μ, z ∉ triangle p → D v e z = 0) ∧
    ∀ f : Pt → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ triangle p →
      ∀ e : Pt, (∫ z, D v e z * f z ∂μ) = -(∫ z, v.1 z * fderiv ℝ f z e ∂μ) := by
  rw [mem_domain]
  exact ⟨fun h => ⟨h.value,h.deriv,h.test⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

example (i : Fin 3) (f : Pt → ℝ) (hf : ContDiff ℝ ∞ f) (u : W hp)
    (h : ⇑u.val.1 =ᵐ[μ] (triangle p).indicator f) :
    ⇑(edgeTrace hp i u) =ᵐ[unitMeasure] f ∘ point p i :=
  edge_smooth hp i hf u h

example (a L : ℝ) : Simple hp a L ↔
    ∃ v : W hp, massPair hp v v = 1 ∧ Solves hp a L v ∧
      ∀ w : W hp, Solves hp a L w → ∃ c : ℝ, w = c • v := Iff.rfl

example (α L : ℝ) (u : W hp) :
    Solves hp α L u ↔ ∀ v : W hp,
      (∫ z in triangle p, u.val.2.1 z * v.val.2.1 z ∂μ) +
      (∫ z in triangle p, u.val.2.2 z * v.val.2.2 z ∂μ) +
      α * ∑ i, Real.sqrt (sideSq p i) *
        (∫ s in Set.Icc (0:ℝ) 1, edgeTrace hp i u s * edgeTrace hp i v s) =
      L * ∫ z in triangle p, u.val.1 z * v.val.1 z ∂μ :=
  solves_integral hp α L u

example {α L : ℝ} {u : W hp} (h : Solves hp α L u)
    (f : Pt → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ triangle p) :
    -(∫ z, u.val.1 z * (sx (sx f) z + sy (sy f) z) ∂μ) =
      L * ∫ z, u.val.1 z * f z ∂μ :=
  interior_equation hp h f hf hc hs

example (ha : 0 < α) (L : ℝ) :
    (∃ u : W hp, u.val.1 ≠ 0 ∧ Solves hp α L u) ↔ ∃ j, eigen hp α j = L :=
  weak_iff hp ha L

example (b : Modes hp α) (f : bulk p) :
    HasSum (fun j => inner ℝ (value hp (b.u j)) f • value hp (b.u j)) f :=
  b.fourier f

example :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let p := α⁻¹ • A x
      let q := α⁻¹ • B x
      ∃ (hp : Chart p) (hq : Chart q),
        scalene p ∧ scalene q ∧ rightAngled p ∧ acute q ∧
        ¬similar p q ∧ Sobolev.area q < Sobolev.area p ∧
        (∀ i : Fin 3, eigen hp α i.val = eigen hq α i.val) ∧
        0.04828627*α^2 < eigen hq α 3 - eigen hp α 3 ∧
        (∀ i : Fin 4, Simple hp α (eigen hp α i.val) ∧ Simple hq α (eigen hq α i.val)) :=
  localized_pair

example (α : ℝ) (ha : 0 < α) :
    ∃ (p q : V) (hp : Chart p) (hq : Chart q),
      scalene p ∧ scalene q ∧ rightAngled p ∧ acute q ∧ ¬similar p q ∧
      Sobolev.area q < Sobolev.area p ∧
      (∀ i : Fin 3, eigen hp α i.val = eigen hq α i.val) ∧
      0.04828627*α^2 < eigen hq α 3 - eigen hp α 3 ∧
      (∀ i : Fin 4, Simple hp α (eigen hp α i.val) ∧ Simple hq α (eigen hq α i.val)) ∧
      Nonempty (Modes hp α) ∧ Nonempty (Modes hq α) :=
  weak_pair α ha

end
end Robin.PDE

open Lean

-- Inspect transitive dependencies, including those hidden behind definitions.
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names : Array Name := #[`Robin.Sobolev.Molli.gradient, `Robin.Sobolev.Molli.bound, `Robin.Sobolev.Molli.approx,
      `Robin.Sobolev.mem_iff_distributionalJet, `Robin.PDE.triangle_eq, `Robin.PDE.jet_iff,
      `Robin.PDE.represents_iff, `Robin.PDE.chart_iff, `Robin.PDE.transfer,
      `Robin.PDE.unique_derivatives, `Robin.PDE.physical_smooth, `Robin.PDE.smooth_dense,
      `Robin.PDE.smooth_derivatives, `Robin.PDE.edge_smooth, `Robin.PDE.solves_integral,
      `Robin.PDE.solves_smooth, `Robin.PDE.interior_equation, `Robin.PDE.eigen_eq,
      `Robin.PDE.weak_iff, `Robin.PDE.exists_modes, `Robin.PDE.value_dense,
      `Robin.PDE.Modes.basis_apply, `Robin.PDE.Modes.fourier, `Robin.PDE.localized_pair,
      `Robin.PDE.weak_pair]
  for name in names do
    unless (← getEnv).contains name do
      throwError "Missing declaration {name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"Checked the weak PDE statements and axiom dependencies of {names.size} declarations."

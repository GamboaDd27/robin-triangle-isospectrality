import Estimates
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A moving-ball argument conditional on two properties of Brouwer degree. -/
namespace Robin
open Set
set_option maxHeartbeats 1500000
abbrev V := Fin 3 → ℝ
abbrev Segment := Icc (0:ℝ) 1
abbrev Der := V →L[ℝ] V

noncomputable def jac (D : Der) : Mat :=
  let v (i : Fin 3) : V := Pi.single i 1
  ⟨D (v 0) 0, D (v 1) 0, D (v 2) 0,
   D (v 0) 1, D (v 1) 1, D (v 2) 1,
   D (v 0) 2, D (v 1) 2, D (v 2) 2⟩

-- Degree at zero on the open sup norm ball. Values outside
-- the natural domain of the degree do not affect the proof.
structure DegreeRules where
  index : ℝ → (V → V) → ℤ
  regular : ∀ (f : V → V) (D : Der), f 0 = 0 → HasFDerivAt f D 0 →
    det (jac D) ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ContinuousOn f (Metric.closedBall 0 r) →
    index r f = (if det (jac D) < 0 then -1 else 1)
  transport : ∀ (H : ℝ → V → V) (r : ℝ), 0 < r →
    ContinuousOn (Function.uncurry H) (Segment ×ˢ Metric.closedBall 0 r) →
    (∀ t ∈ Segment, ∀ h, ‖h‖ = r → H t h ≠ 0) →
    index r (H 0) = index r (H 1)

noncomputable def step (F : V → V) (p : ℝ → V) (t : ℝ) (h : V) :=
  F (p t + h) - F (p t)

theorem step_deriv {F : V → V} {D : Der} {p : ℝ → V} {t : ℝ}
    (h : HasFDerivAt F D (p t)) : HasFDerivAt (step F p t) D 0 := by
  have a := (hasFDerivAt_id (𝕜 := ℝ) (0 : V)).const_add (p t)
  have b : HasFDerivAt F D ((fun x : V => p t + id x) 0) := by simpa using h
  have c := (b.comp 0 a).sub_const (F (p t))
  rw [ContinuousLinearMap.comp_id] at c
  exact c

theorem slice_cont {H : ℝ → V → V} {t r : ℝ}
    (ht : t ∈ Segment)
    (h : ContinuousOn (Function.uncurry H) (Segment ×ˢ Metric.closedBall 0 r)) :
    ContinuousOn (H t) (Metric.closedBall 0 r) :=
  h.comp (f := fun v : V => (t,v)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ht,hx⟩)

theorem path_collision (deg : DegreeRules) {F : V → V} {p : ℝ → V}
    {D₀ D₁ : Der} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (cont : ∀ r : ℝ, 0 < r → r < r₀ →
      ContinuousOn (Function.uncurry (step F p)) (Segment ×ˢ Metric.closedBall 0 r))
    (d₀ : HasFDerivAt F D₀ (p 0)) (d₁ : HasFDerivAt F D₁ (p 1))
    (opp : det (jac D₀) * det (jac D₁) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∃ t ∈ Segment, ∃ h : V, ‖h‖ = r ∧ F (p t+h) = F (p t) := by
  have h₀ : det (jac D₀) ≠ 0 := fun e => by rw [e,zero_mul] at opp; exact (lt_irrefl _ opp)
  have h₁ : det (jac D₁) ≠ 0 := fun e => by rw [e,mul_zero] at opp; exact (lt_irrefl _ opp)
  obtain ⟨u,hu,a⟩ := deg.regular (step F p 0) D₀ (by simp [step]) (step_deriv d₀) h₀
  obtain ⟨v,hv,b⟩ := deg.regular (step F p 1) D₁ (by simp [step]) (step_deriv d₁) h₁
  refine ⟨min r₀ (min u v),lt_min hr₀ (lt_min hu hv),?_⟩
  intro r hr hl
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hl
  obtain ⟨hr1,hr2⟩ := lt_min_iff.mp hy
  have hc := cont r hr hx
  by_contra h
  have avoid : ∀ t ∈ Segment, ∀ w, ‖w‖ = r → step F p t w ≠ 0 := by
    intro t ht w hw eq
    exact h ⟨t,ht,w,hw,sub_eq_zero.mp eq⟩
  have eq := deg.transport (step F p) r hr hc avoid
  rw [a r hr hr1 (slice_cont (by norm_num [Segment]) hc),
      b r hr hr2 (slice_cont (by norm_num [Segment]) hc)] at eq
  rcases mul_neg_iff.mp opp with ⟨h1,h2⟩|⟨h1,h2⟩
  · simp [h2, not_lt.mpr h1.le] at eq
  · simp [h1, not_lt.mpr h2.le] at eq

def Chart (P : V) : Prop := 0 < P 0 ∧ 0 < P 1 ∧
    (P 0)^2 < (P 2)^2+(P 1)^2 ∧ (P 2)^2+(P 1)^2 < (P 0-P 2)^2+(P 1)^2

def Anchor (P : V) : Prop := 1/10 ≤ P 0 ∧ P 0 + 1/10 ≤ P 1 ∧ P 2 = 0

theorem chart_ball {P h : V} (hp : Anchor P) (hr : ‖h‖ ≤ 1/40) : Chart (P+h) := by
  have e (i : Fin 3) : -(1:ℝ)/40 ≤ h i ∧ h i ≤ 1/40 := by
    have hh := (norm_le_pi_norm h i).trans hr
    rw [Real.norm_eq_abs] at hh
    simpa [neg_div] using (abs_le.mp hh)
  obtain ⟨a,b,c⟩ := hp
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  unfold Chart
  simp only [Pi.add_apply,c,zero_add]
  have hA : 0 < P 0+h 0 := by linarith
  have hB : P 0+h 0 < P 1+h 1 := by linarith
  have hC : 2*h 2 < P 0+h 0 := by linarith
  refine ⟨hA,hA.trans hB,?_,?_⟩
  · nlinarith [sq_nonneg (h 2)]
  · nlinarith [mul_pos hA (sub_pos.mpr hC)]

theorem chart_unique {P Q : V} (hp : Chart P) (hq : Chart Q)
    (ha : (P 0)^2 = (Q 0)^2) (hb : (P 2)^2+(P 1)^2 = (Q 2)^2+(Q 1)^2)
    (hc : (P 0-P 2)^2+(P 1)^2 = (Q 0-Q 2)^2+(Q 1)^2) : P = Q := by
  have hu : P 0 = Q 0 := by nlinarith [hp.1, hq.1]
  have hw : P 2 = Q 2 := by
    apply mul_left_cancel₀ hp.1.ne'
    rw [← hu] at hc
    nlinarith
  have hv : P 1 = Q 1 := by rw [hw] at hb; nlinarith [hp.2.1, hq.2.1]
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact hu
  · exact hv
  · exact hw
end Robin

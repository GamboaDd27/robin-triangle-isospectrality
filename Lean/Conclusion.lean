import Spectral
/-!
The scale-free conclusion, with the remaining mathematical premises explicit.
The function S takes the Robin coefficient first, then triangle coordinates.
The third component of S is the third ordered eigenvalue (Lean index 2).
-/
namespace Robin
set_option maxHeartbeats 1800000

def DifferentShapes (P Q : V) : Prop := ∀ c : ℝ, 0 < c → Q ≠ c • P

def Pairs (F : V → V) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ∃ P Q : V, Chart P ∧ Chart Q ∧ P 2 = 0 ∧ ‖Q-P‖ = r ∧ DifferentShapes P Q ∧ F P = F Q

def Decreases (F : V → V) : Prop :=
  ∀ X : V, Chart X → 0 < F X 2 → ∀ c : ℝ, 1 < c → F (c • X) 2 < F X 2

def ThirdPositive (F : V → V) (A B : V) : Prop :=
  ∀ t ∈ Segment, 0 < F (line A B t) 2

theorem different {F : V → V} {P Q : V} (decr : Decreases F) (p : Chart P)
    (q : Chart Q) (hp : 0 < F P 2) (eq : F P = F Q) (ne : ¬ EqualSides P Q) :
    DifferentShapes P Q := by
  intro c hc h
  rcases lt_trichotomy 1 c with h1|h1|h1
  · have z := decr P p hp c h1
    rw [← h,eq] at z
    exact lt_irrefl _ z
  · rw [← h1,one_smul] at h
    exact ne (by rw [h]; exact ⟨rfl,rfl,rfl⟩)
  · have invc : 1 < c⁻¹ := by rw [← one_div,lt_div_iff₀ hc,one_mul]; exact h1
    have z := decr Q q (by rwa [← eq]) c⁻¹ invc
    have hg : c⁻¹ • Q = P := by rw [h,inv_smul_smul₀ hc.ne']
    rw [hg,eq] at z
    exact lt_irrefl _ z

theorem pairs {F : V → V} {A B : V} (h : Matches F A B) (decr : Decreases F)
    (pos : ThirdPositive F A B) : Pairs F := by
  obtain ⟨δ,hδ,a⟩ := h
  refine ⟨δ,hδ,?_⟩
  intro r hr hrd
  obtain ⟨t,ht,Q,hP,hR,hQ,d,n,e⟩ := a r hr hrd
  exact ⟨_,Q,hP,hQ,hR,d,different decr hP hQ (pos t ht) e n,e⟩

theorem chart_scale {P : V} (h : Chart P) {a : ℝ} (ha : 0 < a) : Chart (a • P) := by
  obtain ⟨hp,hq,hx,hy⟩ := h
  simp only [Chart,Pi.smul_apply,smul_eq_mul]
  refine ⟨mul_pos ha hp,mul_pos ha hq,?_,?_⟩
  · nlinarith only [mul_lt_mul_of_pos_left hx (sq_pos_of_pos ha)]
  · nlinarith only [mul_lt_mul_of_pos_left hy (sq_pos_of_pos ha)]

def Scaling (S : ℝ → V → V) : Prop :=
  ∀ (a α : ℝ), 0 < a → ∀ P : V, Chart P →
    S α (a • P) = (a^2)⁻¹ • S (a*α) P

theorem pairs_scale {S : ℝ → V → V} (sc : Scaling S) {α a : ℝ} (ha : 0 < a)
    (h : Pairs (S (a*α))) : Pairs (S α) := by
  obtain ⟨δ,hδ,g⟩ := h
  refine ⟨a*δ,mul_pos ha hδ,?_⟩
  intro r hr hrd
  obtain ⟨P,Q,p,q,h2,d,n,e⟩ := g (r/a) (div_pos hr ha) ((div_lt_iff₀ ha).mpr
    (by rwa [mul_comm δ a]))
  refine ⟨a • P,a • Q,chart_scale p ha,chart_scale q ha,?_,?_,?_,?_⟩
  · simp [Pi.smul_apply,h2]
  · rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,d,mul_div_cancel₀ _ ha.ne']
  · intro c hc hq
    apply n c hc
    rw [smul_comm c a P] at hq
    simpa [inv_smul_smul₀ ha.ne'] using congrArg (fun x : V => a⁻¹ • x) hq
  · rw [sc a α ha _ p,sc a α ha _ q,e]

theorem all_nonzero (deg : DegreeRules) (S : ℝ → V → V) (sc : Scaling S)
    (cN : ContinuousOn (S (-1)) {p | Chart p}) (cP : ContinuousOn (S 1) {p | Chart p})
    (dN : Decreases (S (-1))) (dP : Decreases (S 1))
    (tN : ThirdPositive (S (-1)) n₀ n₁) (tP : ThirdPositive (S 1) p₀ p₁)
    (aN : Inputs (S (-1)) n₀ Nsmall negB en₀ 45) (bN : Inputs (S (-1)) n₁ Nlarge negB en₁ 12)
    (aP : Inputs (S 1) p₀ Pwide posB ep₀ 75) (bP : Inputs (S 1) p₁ Pthin posB ep₁ 130)
    (α : ℝ) (hα : α ≠ 0) : Pairs (S α) := by
  rcases lt_or_gt_of_ne hα with h|h
  · apply pairs_scale sc (α:=α) (inv_pos.mpr (neg_pos.mpr h))
    rw [inv_neg,neg_mul,inv_mul_cancel₀ hα]
    exact pairs (from_negative_data deg cN aN bN) dN tN
  · apply pairs_scale sc (α:=α) (inv_pos.mpr h)
    rw [inv_mul_cancel₀ hα]
    exact pairs (from_positive_data deg cP aP bP) dP tP

end Robin
#print axioms Robin.all_nonzero

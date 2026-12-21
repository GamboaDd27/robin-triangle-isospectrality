import Path
/-! Ordered triangle coordinates and conditional application to both paths. -/
namespace Robin
open Set
set_option maxHeartbeats 2500000
noncomputable def point (x y : ℝ) : V :=
  fun i => if i=0 then x else if i=1 then y else 0
noncomputable def n₀ := point (3/10) (2/5)
noncomputable def n₁ := point (6/5) (8/5)
noncomputable def p₀ := point (3/5) (4/5)
noncomputable def p₁ := point (15/113) (112/113)
noncomputable def line (A B : V) (t : ℝ) := (1-t) • A + t • B
@[simp] theorem line_zero (A B : V) : line A B 0 = A := by simp [line]
@[simp] theorem line_one (A B : V) : line A B 1 = B := by simp [line]

theorem anchor_line {A B : V} (ha : Anchor A) (hb : Anchor B)
    {t : ℝ} (ht : t ∈ Segment) : Anchor (line A B t) := by
  obtain ⟨hu,hv,hw⟩ := ha
  obtain ⟨gu,gv,gw⟩ := hb
  have a := sub_nonneg.mpr ht.2
  have b := ht.1
  unfold Anchor
  simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hw,gw,mul_zero,add_zero]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hu a, mul_le_mul_of_nonneg_left gu b],
    by linarith [mul_le_mul_of_nonneg_left hv a, mul_le_mul_of_nonneg_left gv b],
    trivial⟩

theorem tube {A B : V} (ha : Anchor A) (hb : Anchor B)
    {F : V → V} (hF : ContinuousOn F {P | Chart P}) {r : ℝ} (hr : r < 1/40) :
    ContinuousOn (Function.uncurry (step F (line A B))) (Segment ×ˢ Metric.closedBall 0 r) := by
  have lin : Continuous (line A B) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have e : Continuous (fun z : ℝ × V => line A B z.1) := lin.comp continuous_fst
  apply ContinuousOn.sub (f := fun z : ℝ × V => F (line A B z.1 + z.2))
    (g := fun z : ℝ × V => F (line A B z.1))
  · apply hF.comp (e.add continuous_snd).continuousOn
    intro z hz
    have d : ‖z.2‖ ≤ r := by simpa [Metric.mem_closedBall] using hz.2
    exact chart_ball (anchor_line ha hb hz.1) (d.trans hr.le)
  · apply hF.comp e.continuousOn
    intro z hz
    have hh := chart_ball (h:=0) (anchor_line ha hb hz.1) (by norm_num)
    simpa using hh

def EqualSides (A B : V) : Prop :=
  (A 0)^2 = (B 0)^2 ∧ (A 2)^2+(A 1)^2 = (B 2)^2+(B 1)^2 ∧
    (A 0-A 2)^2+(A 1)^2 = (B 0-B 2)^2+(B 1)^2

def Matches (F : V → V) (A B : V) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ∃ t ∈ Segment, ∃ Q : V, Chart (line A B t) ∧ (line A B t) 2 = 0 ∧
      Chart Q ∧ ‖Q - line A B t‖ = r ∧ ¬ EqualSides (line A B t) Q ∧
      F (line A B t) = F Q

theorem match_path (deg : DegreeRules) {F : V → V} {A B : V} {D E : Der}
    (hF : ContinuousOn F {P | Chart P}) (ha : Anchor A) (hb : Anchor B)
    (hD : HasFDerivAt F D A) (hE : HasFDerivAt F E B)
    (opp : det (jac D) * det (jac E) < 0) : Matches F A B := by
  obtain ⟨δ,hδ,h⟩ := path_collision (p := line A B) (D₀ := D) (D₁ := E) deg
    (by norm_num : (0:ℝ)<1/40) (fun _ _ hr => tube ha hb hF hr)
    (by simpa using hD) (by simpa using hE) opp
  refine ⟨min δ (1/40), lt_min hδ (by norm_num), ?_⟩
  intro r hr hd
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hd
  obtain ⟨t,hm,v,hv,eq⟩ := h r hr hs
  have anc := anchor_line ha hb hm
  have s : Chart (line A B t) := by simpa using chart_ball (h:=0) anc (by norm_num)
  have q := chart_ball (h:=v) anc (by rw [hv]; exact ht.le)
  have dist : ‖line A B t + v - line A B t‖ = r := by simpa using hv
  refine ⟨t,hm,_,s,anc.2.2,q,dist,?_,eq.symm⟩
  rintro ⟨x,y,z⟩
  have hq := chart_unique s q x y z
  rw [← hq,sub_self,norm_zero] at dist
  exact hr.ne dist

def Endpoint (F : V → V) (P : V) (C : Mat) (r : ℝ) : Prop :=
  ∃ (D : Der) (M : Mat) (a : ℝ), HasFDerivAt F D P ∧ Box M C r ∧
    0 < a ∧ det (jac D) = a * det M

theorem negative (deg : DegreeRules) {F : V → V} (hF : ContinuousOn F {P | Chart P})
    (h₀ : Endpoint F n₀ Nsmall 21) (h₁ : Endpoint F n₁ Nlarge 21) : Matches F n₀ n₁ := by
  obtain ⟨D,M,a,d,m,ha,hd⟩ := h₀
  obtain ⟨E,N,b,e,n,hb,he⟩ := h₁
  apply match_path deg hF (by norm_num [Anchor,n₀,point]) (by norm_num [Anchor,n₁,point]) d e
  rw [hd,he]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (neg_small m))
    (mul_pos hb (neg_large n))

theorem positive (deg : DegreeRules) {F : V → V} (hF : ContinuousOn F {P | Chart P})
    (h₀ : Endpoint F p₀ Pwide 9) (h₁ : Endpoint F p₁ Pthin 9) : Matches F p₀ p₁ := by
  obtain ⟨D,M,a,d,m,ha,hd⟩ := h₀
  obtain ⟨E,N,b,e,n,hb,he⟩ := h₁
  apply match_path deg hF (by norm_num [Anchor,p₀,point]) (by norm_num [Anchor,p₁,point]) d e
  rw [hd,he]
  exact mul_neg_of_pos_of_neg (mul_pos ha (pos_wide m))
    (mul_neg_of_pos_of_neg hb (pos_thin n))
end Robin
#print axioms Robin.negative
#print axioms Robin.positive

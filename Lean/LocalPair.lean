import Conclusion
import Mathlib.Tactic.FunProp

/-! Independent localized route for the positive parameter. The cube fixed point
principle and the uniform PDE estimate enter as explicit parameters. -/
namespace Robin.LocalPair
set_option maxHeartbeats 4000000

noncomputable def r : ℝ := 1/100000000
noncomputable def e : ℝ := 1/4000000000
def Cube : Set V := {x | ‖x‖ ≤ r}
def Fixed : Prop := ∀ f : V → V, ContinuousOn f Cube → Set.MapsTo f Cube Cube →
    ∃ x ∈ Cube, f x = x

def A (x : V) := triple (0.2174089230480102+x 0) 1 0
def B (x : V) := triple (0.2159284375046017+x 1) (1.0060818614824194+x 2) 0.09

noncomputable def L (x : V) : V := triple
  ((-59444378*x 0 +60347182*x 1 +5093886*x 2)/1000000)
  ((-104435408*x 0 +104434216*x 1 +41241573*x 2)/1000000)
  ((-143729400*x 0 +140905203*x 1 +109460391*x 2)/1000000)

-- Exact negative inverse, computed from the cofactors.
noncomputable def correct (y : V) : V := triple
  ((5620257901534137*y 0 -5887871096579304*y 1 +1956836720993910*y 2)*1000000/445482740037090089754)
  ((5503914051578328*y 0 -5774663680183398*y 1 +1919597592011106*y 2)*1000000/445482740037090089754)
  ((294774840522576*y 0 -297642111252066*y 1 +94355561782608*y 2)*1000000/445482740037090089754)

theorem inverse (y : V) : L (correct y) = -y := by
  funext i
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num [L,correct,triple] <;> ring

theorem bound {y : V} (hy : ‖y‖ ≤ e) : correct y ∈ Cube := by
  have h (j : Fin 3) : -e ≤ y j ∧ y j ≤ e := by
    have hh := (norm_le_pi_norm y j).trans hy
    rw [Real.norm_eq_abs] at hh
    exact abs_le.mp hh
  obtain ⟨h0,k0⟩ := h 0
  obtain ⟨h1,k1⟩ := h 1
  obtain ⟨h2,k2⟩ := h 2
  unfold e at h0 k0 h1 k1 h2 k2
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ r by norm_num [r])).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num [correct,triple,r] <;> constructor <;> linarith

theorem contCorr : Continuous correct := by
  apply continuous_pi
  intro i
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num [correct,triple] <;> fun_prop

theorem contL : Continuous L := by
  apply continuous_pi
  intro i
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> norm_num [L,triple] <;> fun_prop

theorem solve (fixed : Fixed) (G : V → V) (hc : ContinuousOn G Cube)
    (he : ∀ x ∈ Cube, ‖G x-L x‖ ≤ e) : ∃ x ∈ Cube, G x = 0 := by
  have hT : ContinuousOn (correct ∘ (G-L)) Cube :=
    contCorr.comp_continuousOn (hc.sub contL.continuousOn)
  obtain ⟨x,hx,h⟩ := fixed _ hT (fun z hz => bound (he z hz))
  change correct (G x-L x) = x at h
  have eq := inverse (G x-L x)
  rw [h,neg_sub] at eq
  exact ⟨x,hx,sub_eq_self.mp eq.symm⟩

theorem geometry {x : V} (hx : x ∈ Cube) :
    Chart (A x) ∧ Chart (B x) ∧ A x 2 = 0 ∧ 0 < B x 2 ∧
    DifferentShapes (A x) (B x) ∧ B x 0 * B x 1 < A x 0 * A x 1 := by
  have h (j : Fin 3) : -r ≤ x j ∧ x j ≤ r := by
    have hh := (norm_le_pi_norm x j).trans (show ‖x‖ ≤ r from hx)
    rw [Real.norm_eq_abs] at hh
    exact abs_le.mp hh
  obtain ⟨h0,k0⟩ := h 0
  obtain ⟨h1,k1⟩ := h 1
  obtain ⟨h2,k2⟩ := h 2
  unfold r at h0 k0 h1 k1 h2 k2
  have hh : Anchor (A x) := by norm_num [Anchor,A,triple]; constructor <;> linarith
  have hA : Chart (A x) := by simpa using chart_ball (h:=0) hh (by norm_num)
  have a : 0 < B x 0 := by norm_num [B,triple]; linarith
  have b : B x 0 < B x 1 := by norm_num [B,triple]; linarith
  have c : 2*B x 2 < B x 0 := by norm_num [B,triple]; linarith
  have hB : Chart (B x) := by
    refine ⟨a,a.trans b,?_,?_⟩
    · nlinarith [sq_nonneg (B x 2)]
    · nlinarith [mul_pos a (sub_pos.mpr c)]
  refine ⟨hA,hB,hh.2.2,by norm_num [B,triple],?_,?_⟩
  · intro t _ eq
    have he := congrFun eq 2
    norm_num [A,B,triple] at he
  · have bh : B x 0 ≤ 0.215929 := by norm_num [B,triple]; linarith
    have bk : B x 1 ≤ 1.006082 := by norm_num [B,triple]; linarith
    apply lt_of_le_of_lt (mul_le_mul bh bk (a.trans b).le (by norm_num))
    norm_num [A,triple]
    linarith

theorem localized (fixed : Fixed) (F : V → V) (fourth : V → ℝ)
    (hc : ContinuousOn (fun x => F (A x) - F (B x)) Cube)
    (he : ∀ x ∈ Cube, ‖F (A x)-F (B x)-L x‖ ≤ e)
    (hf : ∀ x ∈ Cube, 0.048 < fourth (B x)-fourth (A x)) :
    ∃ x ∈ Cube, Chart (A x) ∧ Chart (B x) ∧ A x 2 = 0 ∧ 0 < B x 2 ∧
      DifferentShapes (A x) (B x) ∧ B x 0 * B x 1 < A x 0 * A x 1 ∧
      F (A x) = F (B x) ∧ 0.048 < fourth (B x)-fourth (A x) := by
  obtain ⟨x,hx,h⟩ := solve fixed _ hc he
  obtain ⟨a,b,c,d,m,n⟩ := geometry hx
  exact ⟨x,hx,a,b,c,d,m,n,sub_eq_zero.mp h,hf x hx⟩

end Robin.LocalPair
#print axioms Robin.LocalPair.localized

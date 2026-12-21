import CenterTest
/-! Sufficient strip data for the two remaining polynomial inequalities.
Only the centered section-mean term enters Parts. -/
namespace Robin.Simplex
open Robin.LocalPair Finset
noncomputable section
set_option maxHeartbeats 2500000

def coefB (s : Band) := (161.001-s.c)*s.h^2*(20/197)
def coefD (s : Band) := 1-s.γ-161.001*s.a^2*(20/197)

theorem margins (j : Fin 4) :
    let s := bands j
    0.0017 < (1-coefB s)*coefD s-0.127^2*coefB s ∧ coefB s < 0.958 := by
  fin_cases j <;> norm_num [coefB,coefD,bands]

theorem centered_band (i : Fin 4) (p : Parts (bands i)) :
    161.001*(p.osc+p.mean) ≤ p.X^2+p.Y^2+p.edge := by
  let s := bands i
  have h : Good s := (band_check i).1
  have m := margins i
  have sq : coefB s*(p.Y + 0.127*p.X)^2 ≤ coefD s*p.X^2 + p.Y^2 := by
    have hm : 0 ≤ (1-coefB s)*coefD s-0.127^2*coefB s := by linarith only [m.1]
    have u := mul_nonneg hm (sq_nonneg p.X)
    have v := sq_nonneg ((1-coefB s)*p.Y-coefB s*0.127*p.X)
    apply le_of_mul_le_mul_left _ (show 0 < 1-coefB s by linarith only [m.2])
    linarith only [u,v]
  have he := mul_le_mul_of_nonneg_left p.endpoints h.c0
  rw [← mul_assoc] at he
  have hu := he.trans (mul_le_of_le_one_left
    (add_nonneg p.edge0 (mul_nonneg h.gamma.le (sq_nonneg p.X))) h.ct)
  have hv := mul_le_mul_of_nonneg_left p.vertical (show 0 ≤ 161.001-s.c by linarith [h.c1])
  unfold coefB coefD s at *
  linarith only [p.horizontal,hu,hv,sq]

def BandInput (s : Bool) : Prop :=
  ∀ f ∈ core, ∃ t : ∀ i, Parts (bands i),
    centeredMass f = ∑ i : Fin 4, ((t i).osc+(t i).mean) ∧
    ∑ i : Fin 4, ((t i).X^2+(t i).Y^2+(t i).edge) ≤ energy (path s 0) f

theorem center_of_bands {s : Bool} (h : BandInput s) : CenterTest s := by
  intro f hf
  obtain ⟨t,he,le⟩ := h f hf
  rw [he,mul_sum]
  exact (sum_le_sum (fun i _ => centered_band i (t i))).trans le

theorem positive_of_bands (a : BandInput false) (b : BandInput true) :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let P := α⁻¹ • A x
      let R := α⁻¹ • B x
      Chart P ∧ Chart R ∧ P 2 = 0 ∧ 0 < R 2 ∧ DifferentShapes P R ∧
      R 0 * R 1 < P 0 * P 1 ∧
      (∀ i : Fin 3, robin α P i.val = robin α R i.val) ∧
      0.04828627 * α^2 < robin α R 3 - robin α P 3 :=
  positive (center_of_bands a) (center_of_bands b)
end
end Robin.Simplex
#print axioms Robin.Simplex.positive_of_bands

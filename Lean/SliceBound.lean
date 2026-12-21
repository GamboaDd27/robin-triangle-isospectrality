import Shear
/-! Horizontal oscillation, true endpoint cost and a pointwise inequality
before integration in the height parameter. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
open Robin.Simplex Robin.Tri Robin.LocalPair

variable {f X : ℝ → ℝ} {w : ℝ}
def edgeSum (f : ℝ → ℝ) := f 0 ^ 2 + f 1 ^ 2

theorem trace_line {s : Band} (g : Good s) (h : Line f (fun z => w*X z))
    (hw : 0 ≤ w) (ha : w ≤ s.a) :
    s.c*w*(J f)^2 ≤ edgeSum f + s.γ*w*J (fun z => X z^2) := by
  have hg := g.gamma
  have hx := pos (f:=fun z => X z^2) (fun z _ => sq_nonneg _)
  have he : 0 ≤ edgeSum f := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases hw.eq_or_lt with e|hp
  · rw [←e]
    simpa using he
  have ht := endpoint_bound f _ (w/s.γ) (div_pos hp hg)
    (fun x _ => h.deriv x) h.dt.continuousOn
  change (J f)^2 ≤ (1/2+w/s.γ/12)*(edgeSum f + (1/(w/s.γ))*J (fun z => (w*X z)^2)) at ht
  have e : (1/(w/s.γ))*J (fun z => (w*X z)^2) = s.γ*w*J (fun z => X z^2) := by
    simp_rw [mul_pow,scal]
    field_simp
  rw [e] at ht
  have ct : s.c*(w*(1/2+w/s.γ/12)) ≤ 1 := by
    apply le_trans _ g.ct
    apply mul_le_mul_of_nonneg_left _ g.c0
    unfold Band.trace
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha hg.le,pow_le_pow_left₀ hw ha 2]
  calc
    _ ≤ s.c*w*((1/2+w/s.γ/12)*(edgeSum f+s.γ*w*J (fun z => X z^2))) :=
      mul_le_mul_of_nonneg_left ht (mul_nonneg g.c0 hw)
    _ = s.c*(w*(1/2+w/s.γ/12))*(edgeSum f+s.γ*w*J (fun z => X z^2)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ct

theorem horizontal (i : Fin 4) (h : Line f (fun z => w*X z))
    (hw : 0 ≤ w) (ha : w ≤ (bands i).a) :
    161.001*(J (fun z => f z^2)-(J f)^2) ≤
      (161.001*(bands i).a^2*(20/197))*J (fun z => X z^2) := by
  have ht := h.variance
  simp_rw [mul_pow,scal] at ht
  have hx := pos (f:=fun z => X z^2) (fun z _ => sq_nonneg _)
  linarith only [ht,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw ha 2) hx]

theorem point_cost (i : Fin 4) {U t : ℝ} (hu : 0 < U) (ht : 0 ≤ 1-t)
    (ha : U*(1-t) ≤ (bands i).a)
    (h : Line f (fun z => U*(1-t)*X z)) (Y : ℝ → ℝ) (d : ℝ)
    (hv : (161.001-(bands i).c)*(((right i-left i)^2*(20/197))*d^2) ≤
      J (fun z => Y z^2) + coefD (bands i)*J (fun z => X z^2)) :
    161.001*((1-t)*J (fun z => f z^2)) ≤
      ((1-t)*J (fun z => X z^2)+(1-t)*J (fun z => Y z^2)+(1/U)*edgeSum f) +
      (161.001-(bands i).c)*((1-t)*(J f)^2 -
        ((right i-left i)^2*(20/197))*((1-t)*d^2)) := by
  have e := trace_line (band_check i).1 h (mul_nonneg hu.le ht) ha
  have e' : (bands i).c*(1-t)*(J f)^2 ≤
      (1/U)*edgeSum f + (bands i).γ*(1-t)*J (fun z => X z^2) := by
    apply le_of_mul_le_mul_left _ hu
    rw [mul_add,←mul_assoc U (1/U),one_div,mul_inv_cancel₀ hu.ne',one_mul]
    linarith only [e]
  have a := horizontal i h (mul_nonneg hu.le ht) ha
  unfold coefD at hv
  linarith only [e',mul_le_mul_of_nonneg_left a ht,mul_le_mul_of_nonneg_left hv ht]
end
end Robin.Section

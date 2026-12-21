import BandVariance
/-! A single square completion controls the derivative of the mean at
each height. This avoids taking square roots of band energies. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
open Robin.Simplex Robin.Tri Robin.LocalPair

def coeff (P : V) (z : ℝ) := (P 2-P 0*z)/P 1

theorem shearSq (P : V) :
    J (fun z => (coeff P z)^2) = ((P 2)^2-P 0*P 2+(P 0)^2/3)/(P 1)^2 := by
  have e : (fun z => (coeff P z)^2) = fun z =>
    ((P 2)^2-(2*P 0*P 2)*z+(P 0)^2*z^2)/(P 1)^2 := by
    ext z
    rw [coeff,div_pow]
    ring
  have k (f : ℝ → ℝ) (c : ℝ) : J (fun z => f z/c) = J f / c := integral_div _ _
  have x : J (fun z => z) = 1/2 := by
    have t := ipower 1 1
    norm_num [J] at t ⊢
    exact t
  have xx : J (fun z => z^2) = 1/3 := by
    have t := ipower 2 1
    norm_num [J] at t ⊢
    exact t
  rw [e,k,plus,minus,konst,scal,scal,x,xx]
  · ring
  all_goals fun_prop

theorem dualSq {X Y S : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y) (hS : Continuous S)
    (hs : J (fun z => (S z)^2) ≤ 0.127^2)
    {B D : ℝ} (hB : 0 ≤ B) (hb : B < 1) (hm : 0 < (1-B)*D-0.127^2*B) :
    B*(J (fun z => Y z + S z * X z))^2 ≤
      J (fun z => Y z ^ 2) + D * J (fun z => X z ^ 2) := by
  have hd : 0 < D := by
    by_contra! e
    linarith only [hB,hm,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.le) e]
  let m := J (fun z => Y z + S z*X z)
  have e : J (fun z => (2*D*B*m)*(Y z+S z*X z)) ≤
      J (fun z => D*(Y z^2+D*X z^2)+(B*m)^2*(D+S z^2)) := by
    apply mono (by fun_prop) (by fun_prop)
    intro z _
    linarith only [mul_nonneg hd.le (sq_nonneg (Y z-B*m)),sq_nonneg (D*X z-B*m*S z)]
  rw [scal,plus (f:=fun z => D*(Y z^2+D*X z^2)),
    scal D,scal ((B*m)^2),plus (f:=fun z => Y z^2),scal D,
    plus (f:=fun _ => D),konst] at e
  · have k : B*(D+J (fun z => S z^2)) ≤ D := by
      linarith only [hm,mul_le_mul_of_nonneg_left hs hB]
    have v := mul_le_mul_of_nonneg_left k (mul_nonneg hB (sq_nonneg m))
    apply le_of_mul_le_mul_left _ hd
    unfold m at e v
    linarith only [e,v]
  all_goals fun_prop

theorem block_constants (i : Fin 4) :
    0 < 161.001-(bands i).c ∧ 0 ≤ coefB (bands i) ∧ coefB (bands i) < 1 ∧
    0 < (1-coefB (bands i))*coefD (bands i) - 0.127^2*coefB (bands i) := by
  have g := (band_check i).1
  have e := margins i
  have h : 0 < 161.001-(bands i).c := by linarith [g.c1]
  exact ⟨h,by unfold coefB; positivity,by linarith [e.2],by linarith [e.1]⟩

theorem shear (i : Fin 4) {P : V} (hp : Chart P) (hv : P 1 ≤ 1.007)
    (hs : (P 2)^2-P 0*P 2+(P 0)^2/3 ≤ 0.127^2*(P 1)^2)
    {X Y : ℝ → ℝ} (hx : Continuous X) (hy : Continuous Y) (d : ℝ)
    (hd : d = P 1*J (fun z => Y z + coeff P z * X z)) :
    (161.001-(bands i).c)*(((right i-left i)^2*(20/197))*d^2) ≤
      J (fun z => Y z^2) + coefD (bands i)*J (fun z => X z^2) := by
  have h1 := hp.2.1
  have hS : J (fun z => (coeff P z)^2) ≤ 0.127^2 := by
    rw [shearSq]
    exact (div_le_iff₀ (sq_pos_of_pos h1)).mpr hs
  obtain ⟨hc,hB,hb,hm⟩ := block_constants i
  have hgap := sub_pos.mpr (spanCuts i).2.1
  have H := (mul_le_mul_of_nonneg_right hv hgap.le).trans (band_check i).2.2
  have sq := pow_le_pow_left₀ (mul_nonneg h1.le hgap.le) H 2
  rw [hd]
  apply le_trans _ (dualSq hx hy (by unfold coeff; fun_prop) hS hB hb hm)
  unfold coefB
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq hc.le)
    (sq_nonneg (J (fun z => Y z + coeff P z * X z)))]
end
end Robin.Section

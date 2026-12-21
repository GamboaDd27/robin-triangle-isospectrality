import SliceReal
/-! Fubini on reference bands and mass normalization. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
open Robin.Simplex Robin.Tri Robin.LocalPair

variable {f : Z} {u : Pt → ℝ}
def width (t : ℝ) := 1-t
def density (u : Pt → ℝ) (t : ℝ) := (1-t)*meanF u t

theorem density_ct (h : Continuous u) : Continuous (density u) := by
  unfold density meanF
  refine (continuous_const (y:=(1:ℝ)) |>.sub continuous_id).mul ?_
  apply jcts
  unfold Function.uncurry rowF atZ
  fun_prop

theorem spanCuts (i : Fin 4) :
    0 ≤ left i ∧ left i < right i ∧ right i ≤ 1 := by
  fin_cases i <;> norm_num [left,right]

theorem band_slices {l r : ℝ} (hlr : l ≤ r) (hr : r ≤ 1)
    (S : Set Pt) (e : ∀ z : Pt, z ∈ S ↔ z.2 ∈ Icc l r ∧ z.1 ∈ Icc 0 (1-z.2))
    (hS : IsCompact S) (hu : Continuous u) :
    (∫ z, S.indicator u z ∂μ) = ∫ t in l..r, density u t := by
  have hi : Integrable (S.indicator u) μ :=
    (integrable_indicator_iff hS.measurableSet).mpr (hu.continuousOn.integrableOn_compact hS)
  rw [integral_prod_symm _ hi,intervalIntegral.integral_of_le hlr,←integral_Icc_eq_integral_Ioc,
    ←MeasureTheory.integral_indicator measurableSet_Icc]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc l r
  · have h : (fun s => S.indicator u (s,t)) =
        (Icc (0:ℝ) (1-t)).indicator (fun s => u (s,t)) := by
      ext s
      simp only [indicator,e,ht,true_and]
    have h0 : 0 ≤ 1-t := sub_nonneg.mpr (ht.2.trans hr)
    rw [h,MeasureTheory.integral_indicator measurableSet_Icc,indicator_of_mem ht,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h0]
    have g := smul_integral_comp_mul_left (fun s => u (s,t)) (a:=0) (b:=1) (1-t)
    simpa only [mul_zero,mul_one,smul_eq_mul,density,meanF,rowF,J,atZ] using g.symm
  · simp only [indicator,e,ht,false_and,ite_false,integral_zero]

theorem bulk_iff (z : Pt) :
    z ∈ supportR .bulk ↔ z.2 ∈ Icc (0:ℝ) 1 ∧ z.1 ∈ Icc 0 (1-z.2) := by
  simp only [supportR,mem_ofPred_eq,Simplex.top,mem_Icc]
  constructor
  · rintro ⟨⟨a,_⟩,b,c⟩
    exact ⟨⟨b,by linarith⟩,a,by linarith⟩
  · rintro ⟨⟨a,_⟩,b,c⟩
    exact ⟨⟨b,by linarith⟩,a,by linarith⟩

theorem readMeans {F : Space} (h : Reads .bulk (proj 0 F) u) (hu : Continuous u)
    (i : Fin 4) : means F i = ∫ t in left i..right i, density u t := by
  obtain ⟨hl,hg,hr⟩ := spanCuts i
  rw [means_eq,←MeasureTheory.integral_indicator (compact_band i).measurableSet]
  have e : (band i).indicator (⇑(proj 0 F)) =ᵐ[μ] (band i).indicator u := by
    unfold Reads at h
    filter_upwards [h] with z hz
    by_cases k : z ∈ band i
    · rw [indicator_of_mem k,indicator_of_mem k,hz,indicator_of_mem k.1]
    · rw [indicator_of_notMem k,indicator_of_notMem k]
  rw [MeasureTheory.integral_congr_ae e]
  apply band_slices hg.le hr _ _ (compact_band i) hu
  intro z
  rw [band,mem_inter_iff,bulk_iff]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h =>
    ⟨⟨⟨hl.trans h.1.1,h.1.2.trans hr⟩,h.2⟩,h.1⟩⟩

theorem Reads.squared {r : Region} (h : Reads r f u) :
    ‖f‖^2 = ∫ z, (supportR r).indicator (fun z => u z ^ 2) z ∂μ := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply MeasureTheory.integral_congr_ae
  unfold Reads at h
  filter_upwards [h] with z hz
  rw [Real.inner_apply,hz]
  by_cases e : z ∈ supportR r <;> simp [e,sq]

theorem Reads.bulk (h : Reads .bulk f u) (hu : Continuous u) :
    ‖f‖^2 = J (density (fun z => (u z)^2)) := by
  rw [h.squared]
  exact band_slices zero_le_one le_rfl _ bulk_iff (compact .bulk) (hu.pow 2)

theorem Reads.wall {g : ℝ → ℝ} (h : Reads .left f (fun z => g z.1))
    (hg : Continuous g) : ‖f‖^2 = J (fun t => g t^2) := by
  rw [h.squared,slice _ _ (by fun_prop)]
  simp [Simplex.top,J]

theorem Reads.diag {g : ℝ → ℝ} (h : Reads .diagonal f (fun z => g (1-z.1)))
    (hg : Continuous g) : ‖f‖^2 = J (fun t => g t^2) := by
  rw [h.squared,slice _ _ (by fun_prop)]
  have e := integral_comp_sub_left (fun t => g t ^ 2) (a:=0) (b:=1) 1
  simpa [Simplex.top,J] using e
end
end Robin.Section

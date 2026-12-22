import WeakInterior
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The reference triangle, with all three L² components extended by zero
separately. DistributionalDensity constructs the smoothing used below. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- No assumption is made about derivatives across the boundary. -/
def ZeroOff (f : Z) : Prop := ∀ᵐ z ∂μ, z ∉ delta → f z = 0

theorem zeroOff_closed : IsClosed {f : Z | ZeroOff f} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u f hu hf
  obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hu' : ∀ᵐ z ∂μ, ∀ n, z ∉ delta → u n z = 0 :=
    ae_all_iff.mpr (fun n => hu n)
  change ZeroOff f
  unfold ZeroOff
  filter_upwards [hk, hu'] with z hz h
  intro hz'
  exact tendsto_nhds_unique hz (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (h (k i) hz').symm))

theorem zeroOff_reads {f : Z} {u : Pt → ℝ} (h : Reads .bulk f u) : ZeroOff f := by
  unfold Reads at h
  unfold ZeroOff
  filter_upwards [h,delta_ae] with z hz he
  change z ∈ delta ↔ z ∈ supportR .bulk at he
  intro hn
  exact hz.trans (indicator_of_notMem (mt he.mpr hn) _)

theorem zeroOff_coord (P : Interior →L[ℝ] Z)
    (hp : ∀ v ∈ smoothCore, ZeroOff (P v)) (f : H1) : ZeroOff (P f.val) := by
  have hs : (Submodule.span ℝ smoothCore : Set Interior) ⊆
      P ⁻¹' {g : Z | ZeroOff g} := by
    intro v hv
    change v ∈ Submodule.span ℝ smoothCore at hv
    change ZeroOff (P v)
    induction hv using Submodule.span_induction with
    | mem v h => exact hp v h
    | zero =>
      rw [map_zero]
      exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ h _ => h
    | add v w _ _ h k =>
      rw [map_add]
      unfold ZeroOff at *
      filter_upwards [h,k,Lp.coeFn_add (P v) (P w)] with z hv hw ha hn
      rw [ha,Pi.add_apply,hv hn,hw hn,add_zero]
    | smul c v _ h =>
      rw [map_smul]
      unfold ZeroOff at *
      filter_upwards [h,Lp.coeFn_smul c (P v)] with z hv ha hn
      simp [ha, hv hn]
  exact closure_minimal hs (zeroOff_closed.preimage P.continuous) f.property

/-- Graph of the maximal distributional first derivatives on the open simplex.
All functions are real, and all three components are ambient L² representatives. -/
structure DistributionalJet (v : Interior) : Prop where
  val : ZeroOff v.1
  dx : ZeroOff v.2.1
  dy : ZeroOff v.2.2
  ibp : ∀ u : Pt → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ delta →
    (∫ z in delta, v.2.1 z * u z ∂μ) = -(∫ z in delta, v.1 z * sx u z ∂μ) ∧
    (∫ z in delta, v.2.2 z * u z ∂μ) = -(∫ z in delta, v.1 z * sy u z ∂μ)

theorem distributionalJet_of_mem {v : Interior} (hv : v ∈ hOne) : DistributionalJet v := by
  let f : H1 := ⟨v,hv⟩
  let p : Interior →L[ℝ] Z := ContinuousLinearMap.fst ℝ Z (Z × Z)
  let q : Interior →L[ℝ] Z × Z := ContinuousLinearMap.snd ℝ Z (Z × Z)
  let x : Z × Z →L[ℝ] Z := ContinuousLinearMap.fst ℝ Z Z
  let y : Z × Z →L[ℝ] Z := ContinuousLinearMap.snd ℝ Z Z
  constructor
  · exact zeroOff_coord p (by rintro _ ⟨_,_,h,_,_⟩; exact zeroOff_reads h) f
  · exact zeroOff_coord (x.comp q) (by rintro _ ⟨_,_,_,h,_⟩; exact zeroOff_reads h) f
  · exact zeroOff_coord (y.comp q) (by rintro _ ⟨_,_,_,_,h⟩; exact zeroOff_reads h) f
  · intro u hu _ hs
    exact weak_derivatives f hu (Function.support_subset_iff'.mp ((subset_tsupport u).trans hs))

/-- Contract about the barycenter before evaluating the mollified function. -/
def inward (ε : ℝ) (z : Pt) : Pt :=
  ((1-ε)*z.1+ε/3, (1-ε)*z.2+ε/3)

/-- Even on the closed triangle, this entire translated kernel fits in the interior.
The product metric here is the maximum of the two coordinate distances. -/
theorem inward_margin {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {z : Pt}
    (hz : z ∈ supportR .bulk) :
    Metric.closedBall (inward ε z) (ε/8) ⊆ delta := by
  intro w hw
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff,
      Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hw
  rcases hz with ⟨⟨h₁,_⟩,h₂,h₃⟩
  change z.2 ≤ 1-z.1 at h₃
  simp only [inward] at hw
  have h := sub_nonneg.mpr he'
  have a := mul_nonneg h h₁
  have b := mul_nonneg h h₂
  have c := mul_le_mul_of_nonneg_left h₃ h
  change 0 < w.1 ∧ 0 < w.2 ∧ w.1+w.2 < 1
  constructor
  · linarith
  constructor <;> linarith

/-- Shift the kernel to an interior evaluation point. The weak derivative
can be moved onto the kernel without a boundary term or a sign change
in the final identity. -/
theorem kernel_pairings {v : Interior} (hv : DistributionalJet v)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {z : Pt} (hz : z ∈ supportR .bulk)
    {K : Pt → ℝ} (hk : ContDiff ℝ ∞ K) (hs : ∀ w, ε/8 < ‖w‖ → K w = 0) :
    (∫ y in delta, v.2.1 y * K (inward ε z - y) ∂μ) =
      (∫ y in delta, v.1 y * sx K (inward ε z - y) ∂μ) ∧
    (∫ y in delta, v.2.2 y * K (inward ε z - y) ∂μ) =
      (∫ y in delta, v.1 y * sy K (inward ε z - y) ∂μ) := by
  let b := inward ε z
  let u := fun y : Pt => K (b - y)
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hball : tsupport u ⊆ Metric.closedBall b (ε/8) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    apply Function.support_subset_iff'.mpr
    intro y hy
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
    exact hs _ (lt_of_not_ge hy)
  have hc : HasCompactSupport u :=
    (isCompact_closedBall b _).of_isClosed_subset (isClosed_tsupport _) hball
  have h := hv.ibp u hu hc (hball.trans (inward_margin he he' hz))
  have d (y e : Pt) : fderiv ℝ u y e = -fderiv ℝ K (b-y) e := by
    have h₁ := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub b
    have h₂ := (hk.differentiable (by simp) (b-y)).hasFDerivAt.comp y h₁
    change fderiv ℝ (K ∘ HSub.hSub b) y e = _
    rw [h₂.fderiv]
    simp
  have hx (y : Pt) : sx u y = -sx K (b-y) := d y (1,0)
  have hy (y : Pt) : sy u y = -sy K (b-y) := d y (0,1)
  simp only [hx,hy,mul_neg,integral_neg,neg_neg] at h
  exact h

/-- Scalar estimates for the converse.
S n acts on one L² input, R n is its restriction to the triangle, and r n
is the contraction factor. No existence of such a family is assumed elsewhere. -/
structure InteriorSmoothing where
  S : ℕ → Z → Pt → ℝ
  R : ℕ → Z → Z
  r : ℕ → ℝ
  scale : Tendsto r atTop (𝓝 1)
  smooth : ∀ n f, ContDiff ℝ ∞ (S n f)
  reads : ∀ n f, Reads .bulk (R n f) (S n f)
  approx : ∀ f, ZeroOff f → Tendsto (fun n => R n f) atTop (𝓝 f)
  gradient : ∀ n v, DistributionalJet v →
    Reads .bulk (r n • R n v.2.1) (sx (S n v.1)) ∧
    Reads .bulk (r n • R n v.2.2) (sy (S n v.1))

/-- The same smoothing sequence approximates the value and both derivatives. -/
theorem smooth_sequence (a : InteriorSmoothing) (v : Interior) (hv : DistributionalJet v) :
    ∃ w : ℕ → Interior, Tendsto w atTop (𝓝 v) ∧ ∀ n, w n ∈ smoothCore := by
  let w : ℕ → Interior := fun n =>
    (a.R n v.1, a.r n • a.R n v.2.1, a.r n • a.R n v.2.2)
  have hm (n : ℕ) : w n ∈ smoothCore := by
    obtain ⟨x,y⟩ := a.gradient n v hv
    exact ⟨a.S n v.1,a.smooth n _,a.reads n _,x,y⟩
  have hd (f : Z) (h : ZeroOff f) :
      Tendsto (fun n => a.r n • a.R n f) atTop (𝓝 f) := by
    simpa only [one_smul] using a.scale.smul (a.approx f h)
  have hw : Tendsto w atTop (𝓝 v) :=
    (a.approx _ hv.val).prodMk_nhds ((hd _ hv.dx).prodMk_nhds (hd _ hv.dy))
  exact ⟨w, hw, hm⟩

theorem mem_iff_distributionalJet_of_smoothing (a : InteriorSmoothing) (v : Interior) :
    v ∈ hOne ↔ DistributionalJet v := by
  refine ⟨distributionalJet_of_mem, fun hv => ?_⟩
  obtain ⟨w,hw,hm⟩ := smooth_sequence a v hv
  have hc : IsClosed (hOne : Set Interior) := Submodule.isClosed_topologicalClosure _
  exact hc.mem_of_tendsto hw (Eventually.of_forall fun n =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span (hm n)))
end
end Robin.Sobolev
#print axioms Robin.Sobolev.distributionalJet_of_mem
#print axioms Robin.Sobolev.inward_margin
#print axioms Robin.Sobolev.mem_iff_distributionalJet_of_smoothing
#print axioms Robin.Sobolev.kernel_pairings

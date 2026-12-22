import PhysicalRobin

/-! Equivalence to testing with all ambient smooth functions. Compactly
supported interior tests give the distributional Laplace equation. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 3000000
variable {p : V} (hp : Chart p)

/-- Test with a smooth function on the plane, without requiring any boundary
condition on it. The three bulk components of u are zero off the triangle. -/
def Test (α L : ℝ) (u : W hp) (f : Pt → ℝ) : Prop :=
  (∫ z, u.val.2.1 z * sx f z ∂μ) + (∫ z, u.val.2.2 z * sy f z ∂μ) +
    α * ∑ i, Real.sqrt (sideSq p i) *
      (∫ s, edgeTrace hp i u s * f (point p i s) ∂unitMeasure) =
    L * ∫ z, u.val.1 z * f z ∂μ

theorem pair_test {g v : Z} (hg : Vanishes (triangle p) g) {f : Pt → ℝ}
    (hv : ⇑v =ᵐ[μ] (triangle p).indicator f) :
    inner ℝ v g = ∫ z, g z * f z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  unfold Vanishes at hg
  filter_upwards [hg,hv] with z a b
  change g z * v z = _
  rw [b]
  by_cases t : z ∈ triangle p
  · rw [indicator_of_mem t]
  · rw [a t,zero_mul,zero_mul]

theorem test_iff (α L : ℝ) (u v : W hp) {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f)
    (hv : ⇑v.val.1 =ᵐ[μ] (triangle p).indicator f) :
    Test hp α L u f ↔ form hp α v u = L * massPair hp v u := by
  obtain ⟨x,y⟩ := smooth_derivatives hp hf v hv
  have hu := (mem_domain hp _).mp u.property
  have a := hu.deriv (1,0)
  have b := hu.deriv (0,1)
  rw [D_x] at a
  rw [D_y] at b
  have e (i : Fin 3) : inner ℝ (edgeTrace hp i v) (edgeTrace hp i u) =
       ∫ s, edgeTrace hp i u s * f (point p i s) ∂unitMeasure := by
    rw [inner_edge]
    apply integral_congr_ae
    filter_upwards [edge_smooth hp i hf v hv] with s h
    rw [h]; rfl
  rw [form,massPair,pair_test a x,pair_test b y,pair_test hu.value hv]
  simp only [e,Test]

theorem solves_smooth (α L : ℝ) (u : W hp) :
    Solves hp α L u ↔ ∀ f : Pt → ℝ, ContDiff ℝ ∞ f → Test hp α L u f := by
  constructor
  · intro h f hf
    obtain ⟨v,hv,_⟩ := physical_smooth hp hf
    exact (test_iff hp α L u v hf hv).mpr (h v)
  · intro h v
    obtain ⟨w,hw,hm⟩ := smooth_dense hp v
    have c : Continuous (fun g => form hp α g u) := by
      unfold form
      fun_prop
    have d : Continuous (fun g => L * massPair hp g u) := by
      unfold massPair
      fun_prop
    refine tendsto_nhds_unique ((c.tendsto v).comp hw)
      (((d.tendsto v).comp hw).congr' (Eventually.of_forall fun n => ?_))
    obtain ⟨f,hf,k⟩ := hm n
    exact ((test_iff hp α L u _ hf k).mp (h f hf)).symm

include hp in
theorem point_outside (i : Fin 3) (s : ℝ) : point p i s ∉ triangle p := by
  change back p (affine p (arc i s)) ∉ delta
  rw [undo hp]
  fin_cases i <;> simp [arc,delta]

/-- The usual distributional identity -Δu = L u with the Laplacian
acting on the test function. No second weak derivatives of u are assumed. -/
theorem interior_equation {α L : ℝ} {u : W hp} (h : Solves hp α L u)
    (f : Pt → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ triangle p) :
    -(∫ z, u.val.1 z * (sx (sx f) z + sy (sy f) z) ∂μ) =
      L * ∫ z, u.val.1 z * f z ∂μ := by
  have t := (solves_smooth hp α L u).mp h f hf
  have e (i : Fin 3) (s : ℝ) : f (point p i s) = 0 := by
    by_contra hn
    exact point_outside hp i s (hs (subset_tsupport f hn))
  simp only [Test,e,mul_zero,integral_zero,Finset.sum_const_zero,add_zero] at t
  have hu := (mem_domain hp _).mp u.property
  have diff (d : Pt) : ContDiff ℝ ∞ (fun z => fderiv ℝ f z d) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    fun_prop
  have sub (d : Pt) : tsupport (fun z => fderiv ℝ f z d) ⊆ tsupport f :=
    tsupport_fderiv_apply_subset ℝ _
  have compact (d : Pt) : HasCompactSupport (fun z => fderiv ℝ f z d) :=
    (show IsCompact (tsupport f) from hc).of_isClosed_subset (isClosed_tsupport _) (sub d)
  have ibp (d : Pt) := hu.test _ (diff d) (compact d) ((sub d).trans hs) d
  have x := ibp (1,0)
  have y := ibp (0,1)
  rw [D_x] at x
  rw [D_y] at y
  change (∫ z, u.val.2.1 z * sx f z ∂μ) = -(∫ z, u.val.1 z * sx (sx f) z ∂μ) at x
  change (∫ z, u.val.2.2 z * sy f z ∂μ) = -(∫ z, u.val.1 z * sy (sy f) z ∂μ) at y
  have ix : Integrable (fun z => u.val.1 z * sx (sx f) z) μ :=
    partial_product _ (diff (1,0)) (compact _) (1,0)
  have iy : Integrable (fun z => u.val.1 z * sy (sy f) z) μ :=
    partial_product _ (diff (0,1)) (compact _) (0,1)
  simp only [mul_add,integral_add ix iy,neg_add]
  rw [←x,←y,t]

end
end Robin.PDE
#print axioms Robin.PDE.solves_smooth
#print axioms Robin.PDE.interior_equation

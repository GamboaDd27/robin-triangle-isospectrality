import WeakChange
import WeakModes

/-! The physical domain consists of all functions with both distributional
first derivatives in L². The chart supplies a bounded trace to each side. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri Robin.Section MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem pullZ_cont (A : Change) : Continuous (pullZ A) := by
  let c := Real.sqrt (weight A)
  have h (f : Z) : ‖pullZ A f‖ ≤ c * ‖f‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, show c^2 = weight A from Real.sq_sqrt (weight_pos A).le,
      ←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,pull_inner]
  exact ((pullZ A).mkContinuous c h).continuous

theorem jet_cont (A : Change) : Continuous (jet A) := by
  have h := pullZ_cont A
  unfold jet D
  fun_prop

def jetLinear (A : Change) : Interior →ₗ[ℝ] Interior where
  toFun := jet A
  map_add' v w := by
    have d (e : Pt) : D (v+w) e = D v e + D w e := by
      simp only [D,Prod.fst_add,Prod.snd_add]
      module
    simp only [jet,Prod.fst_add,d,map_add]
    rfl
  map_smul' r v := jet_smul A v r

variable {p : V} (hp : Chart p)

theorem chart_iff (v : Interior) : WeakJet (triangle p) v ↔ jet (chartMap hp) v ∈ hOne := by
  have a : chartMap hp ⁻¹' triangle p = delta := by
    ext z
    change back p (chartMap hp z) ∈ delta ↔ z ∈ delta
    rw [chart_apply,undo hp]
  rw [← jet_iff (chartMap hp),a,reference_iff]

/-- The carrier is given entirely by support and weak derivative identities.
Only the submodule laws use the comparison with the reference completion. -/
def domain : Submodule ℝ Interior where
  carrier := {v | WeakJet (triangle p) v}
  zero_mem' := by
    apply (chart_iff hp _).mpr
    exact (hOne.comap (jetLinear (chartMap hp))).zero_mem
  add_mem' := by
    intro v w hv hw
    apply (chart_iff hp _).mpr
    exact (hOne.comap (jetLinear (chartMap hp))).add_mem ((chart_iff hp _).mp hv)
      ((chart_iff hp _).mp hw)
  smul_mem' := by
    intro r v hv
    apply (chart_iff hp _).mpr
    exact (hOne.comap (jetLinear (chartMap hp))).smul_mem r ((chart_iff hp _).mp hv)

abbrev W := ↥(domain hp)

def transfer : W hp ≃L[ℝ] H1 where
  toFun u := ⟨jet (chartMap hp) u.val,(chart_iff hp _).mp u.property⟩
  invFun f := ⟨jet (chartMap hp).symm f.val,by
    apply (chart_iff hp _).mpr
    rw [show jet (chartMap hp) (jet (chartMap hp).symm f.val) = f.val from
      jet_cancel (chartMap hp).symm _]
    exact f.property⟩
  left_inv u := Subtype.ext (jet_cancel (chartMap hp) u.val)
  right_inv f := Subtype.ext (jet_cancel (chartMap hp).symm f.val)
  map_add' u v := Subtype.ext (map_add (jetLinear (chartMap hp)) u.val v.val)
  map_smul' r u := Subtype.ext (jet_smul (chartMap hp) u.val r)
  continuous_toFun := by apply Continuous.subtype_mk; exact (jet_cont (chartMap hp)).comp continuous_subtypeVal
  continuous_invFun := by apply Continuous.subtype_mk; exact (jet_cont (chartMap hp).symm).comp continuous_subtypeVal

theorem mem_domain (v : Interior) : v ∈ domain hp ↔ WeakJet (triangle p) v := Iff.rfl

theorem unique_derivatives (u v : W hp) (h : u.val.1 = v.val.1) : u = v := by
  apply (transfer hp).injective
  apply mass_inj
  exact congrArg (pullZ (chartMap hp)) h

def boundary (i : Fin 3) : W hp →L[ℝ] Z :=
  (trace i).comp (transfer hp).toContinuousLinearMap

theorem reference_reads {f : Pt → ℝ} (u : W hp)
    (h : ⇑u.val.1 =ᵐ[μ] (triangle p).indicator f) :
    Reads .bulk (transfer hp u).val.1 (f ∘ affine p) := by
  change ⇑(pullZ (chartMap hp) u.val.1) =ᵐ[μ] (supportR .bulk).indicator (f ∘ affine p)
  filter_upwards [pullZ_ae (chartMap hp) u.val.1,(quasi (chartMap hp)).ae_eq_comp h,delta_ae]
    with z hz hk hd
  change z ∈ delta ↔ z ∈ supportR .bulk at hd
  change u.val.1 (chartMap hp z) = (triangle p).indicator f (chartMap hp z) at hk
  have m : chartMap hp z ∈ triangle p ↔ z ∈ supportR .bulk := by
    change back p (chartMap hp z) ∈ delta ↔ _
    rwa [chart_apply,undo hp]
  rw [hz,hk]
  by_cases t : z ∈ supportR .bulk
  · rw [indicator_of_mem (m.mpr t),indicator_of_mem t,chart_apply]
    rfl
  · rw [indicator_of_notMem (mt m.mp t),indicator_of_notMem t]

/-- Agreement with usual edge restriction on ambient smooth functions. -/
theorem boundary_smooth {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (u : W hp)
    (h : ⇑u.val.1 =ᵐ[μ] (triangle p).indicator f) :
    Reads .bottom (boundary hp 0 u) (baseF (f ∘ affine p)) ∧
    Reads .diagonal (boundary hp 1 u) (hypF (f ∘ affine p)) ∧
    Reads .left (boundary hp 2 u) (sideF (f ∘ affine p)) := by
  exact trace_smooth (pull p hf) (transfer hp u) (reference_reads hp u h)

theorem inverse_reads {g : Z} {f : Pt → ℝ} (h : Reads .bulk g f) :
    ⇑(pullZ (chartMap hp).symm g) =ᵐ[μ] (triangle p).indicator (f ∘ back p) := by
  unfold Reads at h
  filter_upwards [pullZ_ae (chartMap hp).symm g,
      (quasi (chartMap hp).symm).ae_eq_comp h,(quasi (chartMap hp).symm).ae delta_ae]
    with z hz hk hd
  change (chartMap hp).symm z ∈ delta ↔ (chartMap hp).symm z ∈ supportR .bulk at hd
  change g ((chartMap hp).symm z) = (supportR .bulk).indicator f ((chartMap hp).symm z) at hk
  rw [hz,hk,chart_back hp]
  rw [chart_back hp] at hd
  change z ∈ triangle p ↔ back p z ∈ supportR .bulk at hd
  by_cases t : z ∈ triangle p
  · rw [indicator_of_mem (hd.mp t),indicator_of_mem t]
    rfl
  · rw [indicator_of_notMem (mt hd.mpr t),indicator_of_notMem t]

theorem physical_reads {g : H1} {f : Pt → ℝ} (h : Reads .bulk g.val.1 f) :
    ⇑((transfer hp).symm g).val.1 =ᵐ[μ] (triangle p).indicator (f ∘ back p) :=
  inverse_reads hp h

/-- Every ambient smooth function restricts to a unique physical H¹ element. -/
theorem physical_smooth {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃! u : W hp, ⇑u.val.1 =ᵐ[μ] (triangle p).indicator f := by
  obtain ⟨g,hg⟩ := physical_input p hf
  have h := physical_reads hp hg
  have e : (f ∘ affine p) ∘ back p = f := by
    ext z
    simp only [Function.comp_apply,←chart_back hp,←chart_apply hp,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [e] at h
  exact ⟨_,h,fun v hv => unique_derivatives hp v _ (Lp.ext (hv.trans h.symm))⟩

/-- Smooth restrictions approximate every physical weak jet in all three
L² components simultaneously. -/
theorem smooth_dense (u : W hp) :
    ∃ w : ℕ → W hp, Tendsto w atTop (𝓝 u) ∧
      ∀ n, ∃ f : Pt → ℝ, ContDiff ℝ ∞ f ∧ ⇑(w n).val.1 =ᵐ[μ] (triangle p).indicator f := by
  obtain ⟨v,hv,hm⟩ := smooth_sequence Molli.smoothing (transfer hp u).val
    (distributionalJet_of_mem (transfer hp u).property)
  let g : ℕ → H1 := fun n => ⟨v n, Submodule.le_topologicalClosure _ (Submodule.subset_span (hm n))⟩
  have hg : Tendsto g atTop (𝓝 (transfer hp u)) := tendsto_subtype_rng.mpr hv
  have ht := ((transfer hp).symm.continuous.tendsto _).comp hg
  rw [ContinuousLinearEquiv.symm_apply_apply] at ht
  refine ⟨_,ht,fun n => ?_⟩
  obtain ⟨f,hf,h,_,_⟩ := hm n
  exact ⟨f ∘ back p,hf.comp (by unfold back; fun_prop),physical_reads hp (g := g n) h⟩

/-- The physical trace is uniquely determined by ordinary edge restrictions. -/
theorem boundary_unique (i : Fin 3) (T : W hp →L[ℝ] Z)
    (h : ∀ (f : Pt → ℝ), ContDiff ℝ ∞ f → ∀ u : W hp,
      ⇑u.val.1 =ᵐ[μ] (triangle p).indicator f → T u = boundary hp i u) :
    T = boundary hp i := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨w,ht,hm⟩ := smooth_dense hp u
  have he (n : ℕ) : T (w n) = boundary hp i (w n) := by
    obtain ⟨f,hf,hn⟩ := hm n
    exact h f hf _ hn
  exact tendsto_nhds_unique ((T.continuous.tendsto _).comp ht)
    ((((boundary hp i).continuous.tendsto _).comp ht).congr' (Eventually.of_forall fun n => (he n).symm))

theorem chart_weight : weight (chartMap hp) = (p 0*p 1)⁻¹ := by
  change |(LinearMap.det (linear p))⁻¹| = _
  rw [det_linear,abs_of_pos (inv_pos.mpr (show 0 < p 0*p 1 from jp hp))]

theorem partial_x (f : W hp) :
    WeakModes.dx p (transfer hp f) = pullZ (chartMap hp) f.val.2.1 := by
  have a := D_jet (chartMap hp) f.val ((chartMap hp).symm (1,0))
  rw [ContinuousLinearEquiv.apply_symm_apply,D_x,chart_back hp] at a
  simp only [D,back,zero_div,mul_zero,sub_zero,zero_smul,add_zero] at a
  exact a

theorem partial_y (f : W hp) :
    WeakModes.dy p (transfer hp f) = pullZ (chartMap hp) f.val.2.2 := by
  have a := D_jet (chartMap hp) f.val ((chartMap hp).symm (0,1))
  rw [ContinuousLinearEquiv.apply_symm_apply,D_y,chart_back hp] at a
  have b : (0-p 2*(1/p 1))/p 0 = -(p 2)/(p 0*p 1) := by ring
  simp only [D,back,b] at a
  exact a

/-- Exact identification on the physical chart, including the two partials. -/
theorem smooth_derivatives {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (u : W hp)
    (h : ⇑u.val.1 =ᵐ[μ] (triangle p).indicator f) :
    ⇑u.val.2.1 =ᵐ[μ] (triangle p).indicator (sx f) ∧
    ⇑u.val.2.2 =ᵐ[μ] (triangle p).indicator (sy f) := by
  have r := reference_reads hp u h
  obtain ⟨a,b⟩ := matches_smooth (pull p hf) (transfer hp u) r
  have ax := a.scale (1/p 0)
  have ay := (a.scale (-p 2/(p 0*p 1))).add (b.scale (1/p 1))
  change Reads .bulk (WeakModes.dx p (transfer hp u)) (px p (sx (f ∘ affine p))) at ax
  change Reads .bulk (WeakModes.dy p (transfer hp u))
    (py p (sx (f ∘ affine p)) (sy (f ∘ affine p))) at ay
  rw [(physical_derivs hp hf).1,partial_x] at ax
  rw [(physical_derivs hp hf).2,partial_y] at ay
  have go {v : Z} {g : Pt → ℝ} (e : Reads .bulk (pullZ (chartMap hp) v) (g ∘ affine p)) :
      ⇑v =ᵐ[μ] (triangle p).indicator g := by
    have t := inverse_reads hp e
    have eq : (g ∘ affine p) ∘ back p = g := by
      ext z
      simp only [Function.comp_apply,←chart_back hp,←chart_apply hp,
        ContinuousLinearEquiv.apply_symm_apply]
    rwa [cancel,eq] at t
  exact ⟨go ax,go ay⟩

/-- The distributional definition in terms of ordinary functions on the
open triangle. There are no support or boundary assumptions on f, x or y.
Their values off the triangle are irrelevant. -/
def HasWeakGradient (p : V) (f x y : Pt → ℝ) : Prop :=
  MemLp f 2 (μ.restrict (triangle p)) ∧ MemLp x 2 (μ.restrict (triangle p)) ∧
  MemLp y 2 (μ.restrict (triangle p)) ∧
  ∀ φ : Pt → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ triangle p →
    ∀ e : Pt, (∫ z in triangle p, (e.1*x z + e.2*y z)*φ z ∂μ) =
      -(∫ z in triangle p, f z * fderiv ℝ φ z e ∂μ)

theorem on_triangle {v : Z} {f : Pt → ℝ} (h : Vanishes (triangle p) v)
    (e : ⇑v =ᵐ[μ.restrict (triangle p)] f) :
    ⇑v =ᵐ[μ] (triangle p).indicator f := by
  unfold Vanishes at h
  filter_upwards [h,(ae_restrict_iff' (triangle_open p).measurableSet).mp e] with z a b
  by_cases t : z ∈ triangle p
  · rw [indicator_of_mem t,b t]
  · rw [indicator_of_notMem t,a t]

theorem on_triangle_int {v : Z} {f : Pt → ℝ} (h : Vanishes (triangle p) v)
    (e : ⇑v =ᵐ[μ.restrict (triangle p)] f) (g : Pt → ℝ) :
    (∫ z, v z * g z ∂μ) = ∫ z in triangle p, f z * g z ∂μ := by
  rw [←integral_indicator (triangle_open p).measurableSet]
  apply integral_congr_ae
  filter_upwards [on_triangle h e] with z hz
  rw [hz]
  by_cases t : z ∈ triangle p <;> simp [t]

theorem represent (p : V) {f : Pt → ℝ} (h : MemLp f 2 (μ.restrict (triangle p))) :
    ∃ v : Z, Vanishes (triangle p) v ∧ ⇑v =ᵐ[μ.restrict (triangle p)] f := by
  have m := (triangle_open p).measurableSet
  have a := (memLp_indicator_iff_restrict m.nullMeasurableSet).mpr h
  refine ⟨a.toLp _,?_,?_⟩
  · unfold Vanishes
    filter_upwards [a.coeFn_toLp] with z hz t
    rw [hz,indicator_of_notMem t]
  · filter_upwards [ae_restrict_of_ae a.coeFn_toLp,ae_restrict_mem m] with z hz t
    rw [hz,indicator_of_mem t]

/-- The zero-extended model represents exactly the usual weak gradients,
including uniqueness of the representing jet for each triple. -/
theorem represents_iff (f x y : Pt → ℝ) :
    HasWeakGradient p f x y ↔ ∃! u : W hp,
      ⇑u.val.1 =ᵐ[μ.restrict (triangle p)] f ∧
      ⇑u.val.2.1 =ᵐ[μ.restrict (triangle p)] x ∧
      ⇑u.val.2.2 =ᵐ[μ.restrict (triangle p)] y := by
  have dir (v : Interior) (e : Pt)
      (a : ⇑v.2.1 =ᵐ[μ.restrict (triangle p)] x)
      (b : ⇑v.2.2 =ᵐ[μ.restrict (triangle p)] y) :
      ⇑(D v e) =ᵐ[μ.restrict (triangle p)] fun z => e.1*x z + e.2*y z := by
    filter_upwards [ae_restrict_of_ae (D_ae v e),a,b] with z hz hx hy
    rw [hz,hx,hy]
  constructor
  · rintro ⟨hf,hx,hy,ht⟩
    obtain ⟨f',a,af⟩ := represent p hf
    obtain ⟨x',b,bx⟩ := represent p hx
    obtain ⟨y',c,cy⟩ := represent p hy
    let v : Interior := (f',x',y')
    have d (e : Pt) : Vanishes (triangle p) (D v e) := by
      unfold Vanishes at b c ⊢
      filter_upwards [D_ae v e,b,c] with z hz hb hc t
      rw [hz,show v.2.1 z = 0 from hb t,show v.2.2 z = 0 from hc t]
      simp
    have hv : WeakJet (triangle p) v := by
      refine ⟨a,d,?_⟩
      intro φ hφ hc hs e
      rw [on_triangle_int (d e) (dir v e bx cy),on_triangle_int (v:=v.1) a af]
      exact ht φ hφ hc hs e
    refine ⟨⟨v,hv⟩,⟨af,bx,cy⟩,?_⟩
    intro w hw
    apply unique_derivatives hp
    exact Lp.ext ((on_triangle ((mem_domain hp _).mp w.property).value hw.1).trans
      (on_triangle a af).symm)
  · rintro ⟨u,⟨a,b,c⟩,_⟩
    have h := (mem_domain hp _).mp u.property
    refine ⟨((Lp.memLp _).restrict _).ae_eq a,((Lp.memLp _).restrict _).ae_eq b,
      ((Lp.memLp _).restrict _).ae_eq c,?_⟩
    intro φ hφ hc hs e
    rw [←on_triangle_int (h.deriv e) (dir u.val e b c),←on_triangle_int h.value a]
    exact h.test φ hφ hc hs e

end
end Robin.PDE
#print axioms Robin.PDE.transfer
#print axioms Robin.PDE.boundary_smooth
#print axioms Robin.PDE.smooth_dense
#print axioms Robin.PDE.boundary_unique
#print axioms Robin.PDE.represents_iff

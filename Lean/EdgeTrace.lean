import TriangleH1

/-! Recover an ordinary one-dimensional trace on each closed edge.
Extension in the auxiliary coordinate is a linear isometry with closed
range. Smooth density puts every completed trace in that range. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri Robin.Section MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2400000

abbrev unitMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
abbrev EdgeL2 := Lp ℝ 2 unitMeasure

namespace Edge
local instance : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure]⟩

theorem square : unitMeasure.prod unitMeasure = μ.restrict box :=
  Measure.prod_restrict _ _

theorem measurable_box : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc

theorem fst : MeasurePreserving Prod.fst (μ.restrict box) unitMeasure := by
  rw [← square]
  exact measurePreserving_fst

def extend (f : ℝ → ℝ) : Pt → ℝ := box.indicator (f ∘ Prod.fst)

theorem extend_eq {f g : ℝ → ℝ} (h : f =ᵐ[unitMeasure] g) :
    extend f =ᵐ[μ] extend g := by
  have ht := fst.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [(ae_restrict_iff' measurable_box).mp ht] with z hz
  by_cases e : z ∈ box
  · rw [extend,extend,indicator_of_mem e,indicator_of_mem e]
    exact hz e
  · simp [extend,e]

theorem extend_mem (f : EdgeL2) : MemLp (extend f) 2 μ :=
  (memLp_indicator_iff_restrict measurable_box.nullMeasurableSet).mpr
    ((Lp.memLp f).comp_measurePreserving fst)

def liftFn (f : EdgeL2) : Z := (extend_mem f).toLp _
theorem lift_ae (f : EdgeL2) : ⇑(liftFn f) =ᵐ[μ] extend f := (extend_mem f).coeFn_toLp

theorem lift_inner (f g : EdgeL2) :
    inner ℝ (liftFn f) (liftFn g) = inner ℝ f g := by
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ z, box.indicator (fun z : Pt => inner ℝ (f z.1) (g z.1)) z ∂μ := by
      apply integral_congr_ae
      filter_upwards [lift_ae f,lift_ae g] with z a b
      rw [a,b]
      by_cases t : z ∈ box <;> simp [extend,t]
    _ = _ := by
      rw [integral_indicator measurable_box,←square,
        integral_fun_fst (fun x => inner ℝ (f x) (g x))]
      simp [Measure.real]

def lift : EdgeL2 →ₗᵢ[ℝ] Z where
  toFun := liftFn
  map_add' f g := by
    apply Lp.ext
    filter_upwards [lift_ae (f+g),lift_ae f,lift_ae g,extend_eq (Lp.coeFn_add f g),
      Lp.coeFn_add (liftFn f) (liftFn g)] with z a b c d e
    rw [a,d,e,Pi.add_apply,b,c]
    by_cases t : z ∈ box <;> simp [extend,t]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [lift_ae (r • f),lift_ae f,extend_eq (Lp.coeFn_smul r f),
      Lp.coeFn_smul r (liftFn f)] with z a b c d
    rw [RingHom.id_apply,a,c,d,Pi.smul_apply,b]
    by_cases t : z ∈ box <;> simp [extend,t]
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    exact lift_inner _ _

end Edge

variable {p : V} (hp : Chart p)
def point (p : V) (i : Fin 3) (s : ℝ) := affine p (arc i s)

/-- Identification of the one-dimensional representative for smooth inputs. -/
theorem edge_rep (i : Fin 3) {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (u : W hp)
    (h : ⇑u.val.1 =ᵐ[μ] (triangle p).indicator f) :
    ∃ g : EdgeL2, Edge.lift g = boundary hp i u ∧ ⇑g =ᵐ[unitMeasure] f ∘ point p i := by
  have c : Continuous (f ∘ point p i) := by
    apply hf.continuous.comp
    unfold point
    fin_cases i <;> simp [arc,affine] <;> constructor <;> fun_prop
  have m : MemLp (f ∘ point p i) 2 unitMeasure :=
    (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
      ((c.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  refine ⟨m.toLp _,?_,m.coeFn_toLp⟩
  apply Lp.ext
  refine ((Edge.lift_ae _).trans (Edge.extend_eq m.coeFn_toLp)).trans ?_
  obtain ⟨a,b,d⟩ := boundary_smooth hp hf u h
  fin_cases i
  · exact a.symm
  · exact b.symm
  · exact d.symm

theorem edge_mem (i : Fin 3) (u : W hp) : boundary hp i u ∈ Edge.lift.range := by
  have cl : IsClosed (Set.range Edge.lift) :=
    Edge.lift.isometry.antilipschitzWith.isClosed_range Edge.lift.isometry.uniformContinuous
  obtain ⟨w,ht,hm⟩ := smooth_dense hp u
  apply cl.mem_of_tendsto (((boundary hp i).continuous.tendsto _).comp ht)
  filter_upwards with n
  obtain ⟨f,hf,h⟩ := hm n
  obtain ⟨g,hg,_⟩ := edge_rep hp i hf _ h
  exact ⟨g,hg⟩

def edgeTrace (i : Fin 3) : W hp →L[ℝ] EdgeL2 :=
  Edge.lift.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundary hp i).codRestrict Edge.lift.range (edge_mem hp i))

theorem edge_lift (i : Fin 3) (u : W hp) :
    Edge.lift (edgeTrace hp i u) = boundary hp i u :=
  congrArg Subtype.val (Edge.lift.equivRange.apply_symm_apply
    (⟨boundary hp i u,edge_mem hp i u⟩ : Edge.lift.range))

theorem edge_smooth (i : Fin 3) {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (u : W hp)
    (h : ⇑u.val.1 =ᵐ[μ] (triangle p).indicator f) :
    ⇑(edgeTrace hp i u) =ᵐ[unitMeasure] f ∘ point p i := by
  obtain ⟨g,hg,e⟩ := edge_rep hp i hf _ h
  rwa [Edge.lift.injective ((edge_lift hp i u).trans hg.symm)]

end
end Robin.PDE
#print axioms Robin.PDE.edge_smooth

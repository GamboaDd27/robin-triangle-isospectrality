import DistributionalDensity
/-! Change of variables for L² functions and their two derivative components.
The displayed matrix is the same one used by the physical Cartesian integrals. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000

variable {p : V}
abbrev Change := Pt ≃L[ℝ] Pt

def linear (p : V) : Pt →ₗ[ℝ] Pt :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![p 0,p 2;0,p 1]

theorem linear_eq (p : V) (z : Pt) : linear p z = affine p z := by
  simp [linear,affine]

theorem det_linear (p : V) : LinearMap.det (linear p) = p 0 * p 1 := by
  simp [linear,LinearMap.det_toLin,Matrix.det_fin_two]

def chartMap (hp : Chart p) : Change :=
  ((linear p).equivOfDetNeZero (by rw [det_linear]; exact mul_ne_zero hp.1.ne' hp.2.1.ne')).toContinuousLinearEquiv

theorem chart_apply (hp : Chart p) (z : Pt) : chartMap hp z = affine p z := linear_eq p z
theorem chart_back (hp : Chart p) (z : Pt) : (chartMap hp).symm z = back p z := by
  obtain ⟨w,rfl⟩ := (chartMap hp).surjective z
  rw [ContinuousLinearEquiv.symm_apply_apply,chart_apply,undo hp]

/-- Physical open triangle. -/
def triangle (p : V) : Set Pt := back p ⁻¹' delta

theorem triangle_eq (hp : Chart p) : triangle p = affine p '' delta := by
  ext z
  constructor
  · intro h
    refine ⟨back p z,h,?_⟩
    rw [←chart_back hp,←chart_apply hp,ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨w,hw,rfl⟩
    change back p (affine p w) ∈ delta
    rwa [undo hp]

theorem triangle_open (p : V) : IsOpen (triangle p) := by
  have hd : IsOpen delta := by
    have a : Continuous (fun z : Pt => z.1) := continuous_fst
    have b : Continuous (fun z : Pt => z.2) := continuous_snd
    exact (isOpen_lt (continuous_const (y:=(0:ℝ))) a).inter
      ((isOpen_lt (continuous_const (y:=(0:ℝ))) b).inter
       (isOpen_lt (a.add b) (continuous_const (y:=(1:ℝ)))))
  exact hd.preimage (show Continuous (back p) by unfold back; fun_prop)

variable (A : Change)

def weight : ℝ := |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|
theorem weight_pos : 0 < weight A :=
  abs_pos.mpr (inv_ne_zero A.toLinearEquiv.isUnit_det'.ne_zero)

theorem change_measure : Measure.map A μ = ENNReal.ofReal (weight A) • μ :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar μ A.toLinearEquiv.isUnit_det'.ne_zero

theorem quasi : QuasiMeasurePreserving A μ μ :=
  Measure.LinearMap.quasiMeasurePreserving μ _ A.toLinearEquiv.isUnit_det'.ne_zero

theorem change_int (u : Pt → ℝ) :
    (∫ x, u (A x) ∂μ) = weight A * ∫ y, u y ∂μ := by
  have e : (∫ y, u y ∂Measure.map A μ) = ∫ x, u (A x) ∂μ :=
    integral_map_equiv A.toHomeomorph.toMeasurableEquiv u
  rw [← e,change_measure,integral_smul_measure,ENNReal.toReal_ofReal (weight_pos A).le]
  rfl

theorem pull_mem (f : Z) : MemLp (⇑f ∘ A) 2 μ := by
  have h : MemLp (⇑f) 2 (Measure.map A μ) := by
    rw [change_measure]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map A.continuous.aemeasurable

def pullZ : Z →ₗ[ℝ] Z where
  toFun f := (pull_mem A f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(pull_mem A (f+g)).coeFn_toLp,
      Lp.coeFn_add ((pull_mem A f).toLp _) ((pull_mem A g).toLp _),
      (pull_mem A f).coeFn_toLp, (pull_mem A g).coeFn_toLp,
      (quasi A).ae_eq_comp (Lp.coeFn_add f g)] with z h k a b c
    rw [h,k,Pi.add_apply,a,b]
    exact c
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [(pull_mem A (r • f)).coeFn_toLp,
      Lp.coeFn_smul r ((pull_mem A f).toLp _), (pull_mem A f).coeFn_toLp,
      (quasi A).ae_eq_comp (Lp.coeFn_smul r f)] with z h k a c
    rw [RingHom.id_apply,k,Pi.smul_apply,a,h]
    exact c

theorem pullZ_ae (f : Z) : ∀ᵐ z ∂μ, pullZ A f z = f (A z) := (pull_mem A f).coeFn_toLp

theorem cancel (f : Z) : pullZ A.symm (pullZ A f) = f := by
  apply Lp.ext
  filter_upwards [pullZ_ae A.symm (pullZ A f),(quasi A.symm).ae (pullZ_ae A f)] with z h k
  rw [h,k,ContinuousLinearEquiv.apply_symm_apply]

theorem pull_inner (f g : Z) :
    inner ℝ (pullZ A f) (pullZ A g) = weight A * inner ℝ f g := by
  rw [L2.inner_def, L2.inner_def, ← change_int]
  apply integral_congr_ae
  filter_upwards [pullZ_ae A f,pullZ_ae A g] with z h k
  rw [h,k]

def D (v : Interior) (e : Pt) : Z := e.1 • v.2.1 + e.2 • v.2.2

@[simp] theorem D_x (v : Interior) : D v (1,0) = v.2.1 := by simp [D]
@[simp] theorem D_y (v : Interior) : D v (0,1) = v.2.2 := by simp [D]

/-- Pull back a value and a covector field, using the transpose Jacobian. -/
def jet (v : Interior) : Interior :=
  (pullZ A v.1, pullZ A (D v (A (1,0))), pullZ A (D v (A (0,1))))

theorem D_jet (v : Interior) (e : Pt) : D (jet A v) e = pullZ A (D v (A e)) := by
  have k : A e = e.1 • A (1,0) + e.2 • A (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [k]
  simp only [D,jet,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    map_add,map_smul]
  module

theorem jet_cancel (v : Interior) : jet A.symm (jet A v) = v := by
  change (pullZ A.symm (pullZ A v.1),pullZ A.symm (D (jet A v) _),
    pullZ A.symm (D (jet A v) _)) = v
  rw [D_jet,D_jet,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply,D_x,D_y,cancel,cancel,cancel]

theorem jet_smul (v : Interior) (r : ℝ) : jet A (r • v) = r • jet A v := by
  have e (z : Pt) : D (r • v) z = r • D v z := by
    simp only [D,Prod.smul_fst,Prod.smul_snd]
    module
  simp only [jet,e,map_smul,Prod.smul_fst]
  rfl

end
end Robin.PDE

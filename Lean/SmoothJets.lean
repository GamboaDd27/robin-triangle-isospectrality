import SmoothDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
/-! The smooth core consists of global smooth real functions on the plane,
restricted to the reference simplex, with their true first derivatives. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open scoped ContDiff
def sx (u : Pt → ℝ) (z : Pt) := fderiv ℝ u z (1,0)
def sy (u : Pt → ℝ) (z : Pt) := fderiv ℝ u z (0,1)
def mix (u : Pt → ℝ) (z : Pt) := fderiv ℝ (fderiv ℝ u) z (0,1) (1,0)

theorem smooth_jet {u : Pt → ℝ} (h : ContDiff ℝ ∞ u) :
    RegularJet u (sx u) (sy u) (mix u) := by
  have hd := h.differentiable (by simp)
  have hf : ContDiff ℝ ∞ (fderiv ℝ u) := h.fderiv_right (by simp)
  have hdd := hf.differentiable (by simp)
  have cf := hf.continuous
  have cf' := hf.continuous_fderiv (by simp)
  have x (s t : ℝ) : HasDerivAt (fun x => (x,t)) ((1,0) : Pt) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  have y (s t : ℝ) : HasDerivAt (fun y => (s,y)) ((0,1) : Pt) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
  refine ⟨h.continuous,by unfold sx; fun_prop,by unfold sy; fun_prop,by unfold mix; fun_prop,
    fun s t => (hd (s,t)).hasFDerivAt.comp_hasDerivAt s (x s t),
    fun s t => (hd (s,t)).hasFDerivAt.comp_hasDerivAt t (y s t),?_,?_⟩
  · intro s t
    have e := ((hdd (s,t)).hasFDerivAt.comp_hasDerivAt t (y s t)).clm_apply
      (hasDerivAt_const t ((1,0):Pt))
    rw [map_zero,add_zero] at e
    exact e
  · intro s t
    have e := ((hdd (s,t)).hasFDerivAt.comp_hasDerivAt s (x s t)).clm_apply
      (hasDerivAt_const s ((0,1):Pt))
    rw [map_zero,add_zero] at e
    have sym := (h.contDiffAt (x:=(s,t))).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      simp)
    rw [mix,sym (0,1) (1,0)]
    exact e

theorem smooth_admits {u : Pt → ℝ} (h : ContDiff ℝ ∞ u) :
    Admits u (sx u) (sy u) := realizes (smooth_jet h)

theorem mon_smooth (i j : ℕ) : ContDiff ℝ ∞ (mon i j) := by unfold mon; fun_prop

theorem sx_mon (i j : ℕ) : sx (mon i j) = ma i j := by
  ext z
  have d := (smooth_jet (mon_smooth i j)).dx z.1 z.2
  have e := partial_s (arr i j) z.1 z.2
  simp only [poly_arr] at e
  exact d.unique e

theorem sy_mon (i j : ℕ) : sy (mon i j) = mb i j := by
  ext z
  have d := (smooth_jet (mon_smooth i j)).dy z.1 z.2
  have e : HasDerivAt (fun t => z.1^i*t^j) (poly (dt (arr i j)) z.1 z.2) z.2 := by
    simp_rw [←poly_arr i j]
    exact partial_t _ _ _
  exact d.unique e

abbrev Interior := Z × Z × Z
def smoothCore : Set Interior := {v | ∃ u : Pt → ℝ, ContDiff ℝ ∞ u ∧
    Reads .bulk v.1 u ∧ Reads .bulk v.2.1 (sx u) ∧ Reads .bulk v.2.2 (sy u)}
def hOne := (Submodule.span ℝ smoothCore).topologicalClosure
abbrev H1 := ↥hOne
instance : CompleteSpace H1 :=
  (Submodule.span ℝ smoothCore).isClosed_topologicalClosure.completeSpace_coe

def inside : Space →L[ℝ] Interior := (proj 0).prod ((proj 1).prod (proj 2))

theorem in_hOne (f : Space) : inside f ∈ hOne := by
  have h : ∀ f ∈ core, inside f ∈ hOne := by
    intro x hx
    obtain ⟨n,hn⟩ := polynomial hx
    clear hx
    induction hn using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,j,_,rfl⟩ := h
      have e := showMon i j
      apply Submodule.le_topologicalClosure _ (Submodule.subset_span _)
      refine ⟨mon i j,mon_smooth i j,e.val,?_,?_⟩
      · rw [sx_mon]; exact e.ds
      · rw [sy_mon]; exact e.dt
    | zero => rw [map_zero]; exact hOne.zero_mem
    | add x y _ _ a b => rw [map_add]; exact hOne.add_mem a b
    | smul c x _ a => rw [map_smul]; exact hOne.smul_mem c a
  have cl : IsClosed (hOne : Set Interior) := Submodule.isClosed_topologicalClosure _
  exact closure_minimal (show (core : Set Space) ⊆ inside ⁻¹' (hOne : Set Interior)
    from fun _ hx => h _ hx) (cl.preimage inside.continuous) (dense f)
end
end Robin.Sobolev
#print axioms Robin.Sobolev.smooth_admits

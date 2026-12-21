import SmoothJets
/-! The completion without traces is canonically isomorphic to the
six-component graph. Trace is continuous and agrees with restriction. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open scoped ContDiff

theorem inside_bound (f : Space) : ‖f‖ ≤ 5 * ‖inside f‖ := by
  have e : ‖f‖^2 =
      ‖proj 0 f‖^2+‖proj 1 f‖^2+‖proj 2 f‖^2+‖edge 0 f‖^2+‖edge 1 f‖^2+‖edge 2 f‖^2 := by
    change ‖f.val‖^2 = _
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_six]
    rfl
  have v : ‖inside f‖ = max ‖proj 0 f‖ (max ‖proj 1 f‖ ‖proj 2 f‖) := by
    rw [Prod.norm_def,Prod.norm_def]
    rfl
  have b₀ : ‖proj 0 f‖ ≤ ‖inside f‖ := v.symm ▸ le_max_left _ _
  have b₁ : ‖proj 1 f‖ ≤ ‖inside f‖ := by
    rw [v]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have b₂ : ‖proj 2 f‖ ≤ ‖inside f‖ := by
    rw [v]
    exact (le_max_right _ _).trans (le_max_right _ _)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [e,trace_bound f,pow_le_pow_left₀ (norm_nonneg _) b₀ 2,
    pow_le_pow_left₀ (norm_nonneg _) b₁ 2,pow_le_pow_left₀ (norm_nonneg _) b₂ 2]

theorem read_unique {r : Region} {u : Pt → ℝ} {f g : Z}
    (h : Reads r f u) (k : Reads r g u) : f = g :=
  Lp.ext (Filter.EventuallyEq.trans h (Filter.EventuallyEq.symm k))

theorem closed_inside : IsClosed (Set.range inside) :=
  (inside.antilipschitz_of_bound (K:=5) (by simpa using inside_bound)).isClosed_range
    inside.uniformContinuous

theorem onto : hOne ≤ LinearMap.range inside.toLinearMap := by
  have h : Submodule.span ℝ smoothCore ≤ LinearMap.range inside.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro f ⟨u,h,m,x,y⟩
    obtain ⟨g,k⟩ := smooth_admits h
    exact ⟨g,Prod.ext (read_unique k.m m) (Prod.ext (read_unique k.x x) (read_unique k.y y))⟩
  exact closure_minimal (show (Submodule.span ℝ smoothCore : Set Interior) ⊆
    Set.range inside from fun _ h' => h h') closed_inside

def strip : Space →L[ℝ] H1 := inside.codRestrict hOne in_hOne

theorem strip_surj : Function.Surjective strip := by
  intro f
  obtain ⟨g,hg⟩ := onto f.property
  exact ⟨g,Subtype.ext hg⟩
theorem strip_inj : Function.Injective strip := by
  intro f g h
  exact Simplex.injective (congrArg (fun p : H1 => p.val.1) h)

def equiv : Space ≃L[ℝ] H1 := ContinuousLinearEquiv.ofBijective strip
  (LinearMap.ker_eq_bot.mpr strip_inj) (LinearMap.range_eq_top.mpr strip_surj)

theorem interior_entries (f : Space) :
    (equiv f).val = (proj 0 f,proj 1 f,proj 2 f) := rfl

def trace (i : Fin 3) : H1 →L[ℝ] Z := (edge i).comp equiv.symm.toContinuousLinearMap
theorem trace_eq (f : Space) (i : Fin 3) : trace i (equiv f) = edge i f := by
  change edge i (equiv.symm (equiv f)) = _
  rw [equiv.symm_apply_apply]

theorem trace_smooth {u : Pt → ℝ} (h : ContDiff ℝ ∞ u) (f : H1)
    (m : Reads .bulk f.val.1 u) :
    Reads .bottom (trace 0 f) (baseF u) ∧ Reads .diagonal (trace 1 f) (hypF u) ∧
    Reads .left (trace 2 f) (sideF u) := by
  obtain ⟨g,k⟩ := smooth_admits h
  obtain ⟨v,rfl⟩ := equiv.surjective f
  rw [interior_entries] at m
  have e : v = g := Simplex.injective (read_unique m k.m)
  rw [e,trace_eq,trace_eq,trace_eq]
  exact ⟨k.e,k.h,k.s⟩

theorem mass_inj : Function.Injective (fun f : H1 => f.val.1) := by
  intro f g
  obtain ⟨v,rfl⟩ := equiv.surjective f
  obtain ⟨w,rfl⟩ := equiv.surjective g
  intro h
  exact congrArg equiv (Simplex.injective h)
end
end Robin.Sobolev
#print axioms Robin.Sobolev.equiv
#print axioms Robin.Sobolev.trace_smooth

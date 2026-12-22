import JetChange

/-! Distributional derivatives in Cartesian coordinates on an arbitrary
open set. The ambient L² representatives are zero off the set, so testing
uses whole-space integrals. Only interior test functions are allowed. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000

def Vanishes (Ω : Set Pt) (f : Z) := ∀ᵐ z ∂μ, z ∉ Ω → f z = 0

/-- The graph of the two maximal L² weak derivatives. Directional testing
packages the two integration by parts identities into one statement. -/
structure WeakJet (Ω : Set Pt) (v : Interior) : Prop where
  value : Vanishes Ω v.1
  deriv : ∀ e, Vanishes Ω (D v e)
  test : ∀ (u : Pt → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ Ω →
    ∀ e : Pt, (∫ z, D v e z * u z ∂μ) = -(∫ z, v.1 z * fderiv ℝ u z e ∂μ)

theorem D_ae (v : Interior) (e : Pt) :
    ∀ᵐ z ∂μ, D v e z = e.1 * v.2.1 z + e.2 * v.2.2 z := by
  filter_upwards [Lp.coeFn_add (e.1 • v.2.1) (e.2 • v.2.2),
    Lp.coeFn_smul e.1 v.2.1,Lp.coeFn_smul e.2 v.2.2] with z h a b
  rw [D,h,Pi.add_apply,a,b]
  rfl

theorem test_product (f : Z) {g : Pt → ℝ} (h : Continuous g) (k : HasCompactSupport g) :
    Integrable (fun z => f z * g z) μ := by
  simpa only [smul_eq_mul, mul_comm] using
    (Molli.loc f).integrable_smul_left_of_hasCompactSupport h k

theorem partial_product (f : Z) {u : Pt → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (e : Pt) :
    Integrable (fun z => f z * fderiv ℝ u z e) μ := by
  apply test_product
  · have := hu.continuous_fderiv (by simp)
    fun_prop
  · apply (hc.fderiv ℝ).mono
    intro z
    exact mt fun h : fderiv ℝ u z = 0 => by simp [h]

theorem reference_iff (v : Interior) : WeakJet delta v ↔ v ∈ hOne := by
  rw [mem_iff_distributionalJet]
  constructor
  · intro h
    have a : ZeroOff v.2.1 := by simpa [Vanishes,ZeroOff] using h.deriv (1,0)
    have b : ZeroOff v.2.2 := by simpa [Vanishes,ZeroOff] using h.deriv (0,1)
    refine ⟨h.value,a,b,?_⟩
    intro u hu hc hs
    rw [Molli.restrict_int a, Molli.restrict_int b, Molli.restrict_int h.value,
      Molli.restrict_int h.value]
    exact ⟨by simpa [sx] using h.test u hu hc hs (1,0),
      by simpa [sy] using h.test u hu hc hs (0,1)⟩
  · intro h
    refine ⟨h.val,?_,?_⟩
    · intro e
      have a := h.dx
      have b := h.dy
      unfold ZeroOff at a b
      unfold Vanishes
      filter_upwards [D_ae v e,a,b] with z hd hx hy hz
      rw [hd,hx hz,hy hz,mul_zero,mul_zero,add_zero]
    intro u hu hc hs e
    obtain ⟨a,b⟩ := h.ibp u hu hc hs
    rw [Molli.restrict_int h.dx, Molli.restrict_int h.val] at a
    rw [Molli.restrict_int h.dy, Molli.restrict_int h.val] at b
    have hu' (z : Pt) : fderiv ℝ u z e = e.1*sx u z + e.2*sy u z := by
      have d : e = e.1 • ((1,0):Pt) + e.2 • ((0,1):Pt) := by ext <;> simp
      calc
        _ = fderiv ℝ u z (e.1 • ((1,0):Pt) + e.2 • ((0,1):Pt)) := congrArg _ d
        _ = _ := by rw [map_add,map_smul,map_smul]; rfl
    have t₁ : Integrable (fun z => v.1 z * sx u z) μ := partial_product _ hu hc (1,0)
    have t₂ : Integrable (fun z => v.1 z * sy u z) μ := partial_product _ hu hc (0,1)
    calc
      _ = ∫ z, e.1 * (v.2.1 z * u z) + e.2 * (v.2.2 z * u z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [D_ae v e] with z hz
        rw [hz]; ring
      _ = -(∫ z, e.1 * (v.1 z * sx u z) + e.2 * (v.1 z * sy u z) ∂μ) := by
        rw [integral_add ((test_product _ hu.continuous hc).const_mul _)
            ((test_product _ hu.continuous hc).const_mul _),
          integral_add (t₁.const_mul _) (t₂.const_mul _)]
        simp only [integral_const_mul,a,b]
        ring
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        rw [hu']; ring

variable {Ω : Set Pt} {v : Interior} (A : Change)
theorem Vanishes.pull {g : Z} (h : Vanishes Ω g) : Vanishes (A ⁻¹' Ω) (pullZ A g) := by
  unfold Vanishes at *
  filter_upwards [pullZ_ae A g,(quasi A).ae h] with z hz k hn
  exact hz.trans (k hn)

theorem pairing (f : Z) (u : Pt → ℝ) :
    (∫ z, pullZ A f z * u z ∂μ) = weight A * ∫ y, f y * u (A.symm y) ∂μ := by
  rw [← change_int]
  apply integral_congr_ae
  filter_upwards [pullZ_ae A f] with z h
  rw [h,ContinuousLinearEquiv.symm_apply_apply]

theorem WeakJet.pull (h : WeakJet Ω v) : WeakJet (A ⁻¹' Ω) (jet A v) := by
  refine ⟨h.value.pull A,?_,?_⟩
  · intro e
    rw [D_jet]
    exact (h.deriv _).pull A
  intro u hu hc hs e
  let w := u ∘ A.symm
  have hw : ContDiff ℝ ∞ w := hu.comp A.symm.contDiff
  have hwc : HasCompactSupport w := hc.comp_homeomorph A.symm.toHomeomorph
  have hws : tsupport w ⊆ Ω := by
    intro z hz
    have k := hs (show A.symm z ∈ tsupport u from
      tsupport_comp_subset_preimage u A.symm.continuous hz)
    change A (A.symm z) ∈ Ω at k
    rwa [ContinuousLinearEquiv.apply_symm_apply] at k
  have d (y : Pt) : fderiv ℝ w y (A e) = fderiv ℝ u (A.symm y) e := by
    have t := (hu.differentiable (by simp) (A.symm y)).hasFDerivAt.comp y A.symm.hasFDerivAt
    rw [show w = u ∘ A.symm from rfl,t.fderiv,ContinuousLinearMap.comp_apply]
    simp
  have ht := h.test w hw hwc hws (A e)
  simp only [d] at ht
  rw [D_jet,pairing]
  change weight A * (∫ y, D v (A e) y * w y ∂μ) =
    -(∫ z, pullZ A v.1 z * fderiv ℝ u z e ∂μ)
  rw [pairing A v.1 (fun z => fderiv ℝ u z e),ht,mul_neg]

theorem jet_iff (Ω : Set Pt) (v : Interior) :
    WeakJet (A ⁻¹' Ω) (jet A v) ↔ WeakJet Ω v := by
  refine ⟨fun h => ?_,fun h => h.pull A⟩
  have k := h.pull A.symm
  have e : A.symm ⁻¹' (A ⁻¹' Ω) = Ω := by ext z; simp
  rwa [e,jet_cancel] at k
end
end Robin.PDE
#print axioms Robin.PDE.jet_iff

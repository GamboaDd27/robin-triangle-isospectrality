import PhysicalSpectrum

/-! The eigenfunctions form a Hilbert basis of the entire physical L²
space. This includes functions with no weak first derivatives. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri Robin.Section MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {p : V} (hp : Chart p) {α : ℝ}

/-- L² of the physical triangle, represented by zero extension to the plane. -/
def bulk (p : V) : Submodule ℝ Z where
  carrier := {f | Vanishes (triangle p) f}
  zero_mem' := by
    change Vanishes _ _
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with z h _
    exact h
  add_mem' := by
    intro f g hf hg
    change Vanishes (triangle p) f at hf
    change Vanishes (triangle p) g at hg
    change Vanishes _ _
    unfold Vanishes at *
    filter_upwards [Lp.coeFn_add f g,hf,hg] with z h a b t
    rw [h,Pi.add_apply,a t,b t,zero_add]
  smul_mem' := by
    intro r f hf
    change Vanishes (triangle p) f at hf
    change Vanishes _ _
    unfold Vanishes at *
    filter_upwards [Lp.coeFn_smul r f,hf] with z h a t
    rw [h,Pi.smul_apply,a t,smul_zero]

theorem bulk_closed (p : V) : IsClosed (bulk p : Set Z) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u f hu hf
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have h : ∀ᵐ z ∂μ, ∀ n, z ∉ triangle p → u n z = 0 := ae_all_iff.mpr (fun n => hu n)
  change Vanishes _ _
  unfold Vanishes
  filter_upwards [hk,h] with z hz a t
  exact tendsto_nhds_unique hz (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (a (k i) t).symm))

instance (p : V) : CompleteSpace ↥(bulk p) := (bulk_closed p).completeSpace_coe

def value (u : W hp) : bulk p := ⟨u.val.1,((mem_domain hp _).mp u.property).value⟩

/-- Only the scalar convolution estimate is needed here. -/
theorem value_dense (f : bulk p) :
    ∃ w : ℕ → W hp, Tendsto (fun n => value hp (w n)) atTop (𝓝 f) := by
  let F := pullZ (chartMap hp) f.val
  have t : chartMap hp ⁻¹' triangle p = delta := by
    ext z
    change back p (chartMap hp z) ∈ delta ↔ _
    rw [chart_apply,undo hp]
  have a := (show Vanishes (triangle p) f.val from f.property).pull (chartMap hp)
  rw [t] at a
  have d := Molli.approx F a
  have e (n : ℕ) : ∃ g : H1, g.val.1 = Molli.R n F := by
    obtain ⟨v,hv⟩ := smooth_admits (Molli.smooth n F)
    exact ⟨equiv v,read_unique hv.m (Molli.reads n F)⟩
  choose g hg using e
  refine ⟨fun n => (transfer hp).symm (g n),tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun n => pullZ (chartMap hp).symm (g n).val.1) atTop (𝓝 f.val)
  simp_rw [hg]
  have k := ((pullZ_cont (chartMap hp).symm).tendsto F).comp d
  rw [show pullZ (chartMap hp).symm F = f.val from cancel _ _] at k
  exact k

variable {hp}
theorem Modes.orthonormal (b : Modes hp α) :
    Orthonormal ℝ (fun j => value hp (b.u j)) :=
  orthonormal_iff_ite.mpr b.ortho

/-- Bessel applied to the approximation error transfers completeness from
the form domain to all of L². -/
theorem Modes.total (b : Modes hp α) :
    (Submodule.span ℝ (Set.range fun j => value hp (b.u j)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  have h (j : ℕ) : inner ℝ (value hp (b.u j)) f = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨j,rfl⟩)
  have bound (w : W hp) : ‖value hp w‖ ^ 2 ≤ ‖value hp w - f‖ ^ 2 := by
    have a := b.orthonormal.tsum_inner_products_le (value hp w - f)
    have e (j : ℕ) : ‖inner ℝ (value hp (b.u j)) (value hp w - f)‖ ^ 2 =
        massPair hp w (b.u j) ^ 2 := by
      rw [inner_sub_right,h,sub_zero,Real.norm_eq_abs,sq_abs,real_inner_comm]
      rfl
    simp_rw [e] at a
    rw [(b.parseval w).tsum_eq,massPair,real_inner_self_eq_norm_sq] at a
    exact a
  obtain ⟨w,hw⟩ := value_dense hp f
  have c := le_of_tendsto_of_tendsto (hw.norm.pow 2)
    ((hw.sub (tendsto_const_nhds (x:=f))).norm.pow 2) (Eventually.of_forall fun n => bound (w n))
  change f = 0
  simpa [sq_nonpos_iff] using c

def Modes.basis (b : Modes hp α) : HilbertBasis ℕ ℝ ↥(bulk p) :=
  HilbertBasis.mkOfOrthogonalEqBot b.orthonormal b.total

theorem Modes.basis_apply (b : Modes hp α) (j : ℕ) : b.basis j = value hp (b.u j) := by
  rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem Modes.fourier (b : Modes hp α) (f : bulk p) :
    HasSum (fun j => inner ℝ (value hp (b.u j)) f • value hp (b.u j)) f := by
  simpa only [HilbertBasis.repr_apply_apply,b.basis_apply] using b.basis.hasSum_repr f

end
end Robin.PDE
#print axioms Robin.PDE.value_dense
#print axioms Robin.PDE.Modes.fourier

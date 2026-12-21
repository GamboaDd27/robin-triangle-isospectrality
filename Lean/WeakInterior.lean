import PhysicalIntegral
/-! The derivative components of every completed element satisfy the
distributional integration by parts identities on the open simplex. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open scoped ContDiff
def delta : Set Pt := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}
theorem delta_ae : delta =ᵐ[μ] supportR .bulk := by
  filter_upwards [ae_regular] with z h
  change (0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1) ↔ (z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc 0 (1-z.1))
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a.le,by linarith⟩,b.le,by linarith⟩
  · rintro ⟨⟨a,_⟩,b,c⟩
    have d := lt_of_le_of_ne c h.2.2
    exact ⟨lt_of_le_of_ne a h.1.symm,lt_of_le_of_ne b h.2.1.symm,by linarith⟩

theorem greenX (f g : Space) :
    inner ℝ (proj 1 f) (proj 0 g) + inner ℝ (proj 0 f) (proj 1 g) =
    inner ℝ (edge 1 f) (edge 1 g) - inner ℝ (edge 2 f) (edge 2 g) := by
  apply sub_eq_zero.mp
  refine Simplex.extend (fun g => inner ℝ (proj 1 f) (proj 0 g) +
    inner ℝ (proj 0 f) (proj 1 g) -
    (inner ℝ (edge 1 f) (edge 1 g) - inner ℝ (edge 2 f) (edge 2 g)))
    (by fun_prop) (by intros; simp only [map_add,inner_add_right]; ring)
    (by intros; simp only [map_smul,real_inner_smul_right]; ring) ?_ g
  intro p
  rw [pr0,pr1,side_eval,side_eval,show region 1 = .diagonal from rfl,
    show region 2 = .left from rfl,parts1]
  ring

theorem greenY (f g : Space) :
    inner ℝ (proj 2 f) (proj 0 g) + inner ℝ (proj 0 f) (proj 2 g) =
    inner ℝ (edge 1 f) (edge 1 g) - inner ℝ (edge 0 f) (edge 0 g) := by
  apply sub_eq_zero.mp
  refine Simplex.extend (fun g => inner ℝ (proj 2 f) (proj 0 g) +
    inner ℝ (proj 0 f) (proj 2 g) -
    (inner ℝ (edge 1 f) (edge 1 g) - inner ℝ (edge 0 f) (edge 0 g)))
    (by fun_prop) (by intros; simp only [map_add,inner_add_right]; ring)
    (by intros; simp only [map_smul,real_inner_smul_right]; ring) ?_ g
  intro p
  rw [pr0,pr2,side_eval,side_eval,show region 1 = .diagonal from rfl,
    show region 0 = .bottom from rfl,parts2]
  ring

theorem test_inner (f : Z) {g : Z} {u : Pt → ℝ} (k : Reads .bulk g u) :
    inner ℝ f g = ∫ z in delta, f z * u z ∂μ := by
  rw [L2.inner_def,setIntegral_congr_set delta_ae,←integral_indicator (compact .bulk).measurableSet]
  apply integral_congr_ae
  unfold Reads at k
  filter_upwards [k] with z h
  rw [Real.inner_apply,h]
  by_cases e : z ∈ supportR .bulk <;> simp [e]

theorem read_vanish {r : Region} {f : Z} {u : Pt → ℝ}
    (k : Reads r f u) (e : ∀ z, u z = 0) : f = 0 := by
  apply Lp.ext
  unfold Reads at k
  filter_upwards [k,Lp.coeFn_zero ℝ 2 μ] with z h g
  rw [h,g]
  by_cases a : z ∈ supportR r <;> simp [a,e]

theorem weak_derivatives (f : H1) {u : Pt → ℝ}
    (h : ContDiff ℝ ∞ u) (hu : ∀ z, z ∉ delta → u z = 0) :
    (∫ z in delta, f.val.2.1 z * u z ∂μ) = -(∫ z in delta, f.val.1 z * sx u z ∂μ) ∧
    (∫ z in delta, f.val.2.2 z * u z ∂μ) = -(∫ z in delta, f.val.1 z * sy u z ∂μ) := by
  obtain ⟨g,k⟩ := smooth_admits h
  obtain ⟨v,rfl⟩ := equiv.surjective f
  have a : edge 0 g = 0 := read_vanish k.e fun z => hu (z.1,0) (by simp [delta])
  have b : edge 1 g = 0 := read_vanish k.h fun z => hu (z.1,1-z.1) (by simp [delta])
  have c : edge 2 g = 0 := read_vanish k.s fun z => hu (0,z.1) (by simp [delta])
  have m : Reads .bulk (proj 0 g) u := k.m
  have x : Reads .bulk (proj 1 g) (sx u) := k.x
  have y : Reads .bulk (proj 2 g) (sy u) := k.y
  have e₁ := greenX v g
  have e₂ := greenY v g
  rw [b,c,inner_zero_right,inner_zero_right,sub_zero] at e₁
  rw [b,a,inner_zero_right,inner_zero_right,sub_zero] at e₂
  rw [interior_entries,←test_inner _ m,←test_inner _ x,←test_inner _ m,←test_inner _ y]
  exact ⟨eq_neg_of_add_eq_zero_left e₁,eq_neg_of_add_eq_zero_left e₂⟩
end
end Robin.Sobolev
#print axioms Robin.Sobolev.weak_derivatives

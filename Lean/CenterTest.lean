import Rellich
import Assembly
/-! Two scalar inequalities on a dense class imply the localized result. -/
namespace Robin.Simplex
open Robin.Poly Robin.Tri MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000
open Robin.LocalPair Robin.LocalPair.Numeric Finset

def band (i : Fin 4) := supportR .bulk ∩ {z : Pt | z.2 ∈ Set.Icc (left i) (right i)}
def area (i : Fin 4) := (right i-left i)*(1-(right i+left i)/2)
theorem area_pos (i : Fin 4) : 0 < area i := by
  fin_cases i <;> norm_num [area,left,right]

theorem compact_band (i : Fin 4) : IsCompact (band i) :=
  (compact .bulk).inter_right (isClosed_Icc.preimage continuous_snd)
def flag (i : Fin 4) : Z :=
  indicatorConstLp 2 (compact_band i).measurableSet (compact_band i).measure_lt_top.ne 1
def means : Space →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i => (innerSL ℝ (flag i)).comp (proj 0)
theorem means_eq (f : Space) (i : Fin 4) :
    means f i = ∫ z in band i, proj 0 f z ∂μ :=
  L2.inner_indicatorConstLp_one (compact_band i).measurableSet
    (compact_band i).measure_lt_top.ne (proj 0 f)

def centeredMass (f : Space) :=
  ‖proj 0 f‖^2 - ∑ i : Fin 4, (means f i)^2 / area i

def energy (p : V) (f : Space) :=
  ‖grad p (proj 1 f) (proj 2 f)‖^2 + ∑ i : Fin 3, ρ p i * ‖edge i f‖^2

theorem formula (p : V) (f : Space) : reference.ref.q 1 p f f = energy p f :=
  reference.diag p f
theorem energy_cts (p : V) : Continuous (energy p) := by
  unfold energy
  simp only [grad,two_sq,gx,gy]
  fun_prop
theorem mass_cts : Continuous centeredMass := by unfold centeredMass; fun_prop

/-- The open Lean obligation. The quantifier ranges over all finite real
linear combinations of the polynomial jets, of unrestricted degree. -/
def CenterTest (s : Bool) : Prop :=
  ∀ f ∈ core, 161.001 * centeredMass f ≤ energy (path s 0) f

theorem lifted {s : Bool} (h : CenterTest s) (f : Space) :
    161.001 * centeredMass f ≤ energy (path s 0) f :=
  closure_minimal (show (core : Set Space) ⊆
    {g | 161.001 * centeredMass g ≤ energy (path s 0) g} from fun _ hg => h _ hg)
    (isClosed_le (continuous_const.mul mass_cts) (energy_cts _)) (dense f)

def partition {s : Bool} (h : CenterTest s) {x : V} (hx : x ∈ Cube) :
    Partition reference.ref.M (q reference.ref s x) where
  integrals := means.toLinearMap
  restrict f hf := by
    have c := lifted h f
    have he : means f = 0 := hf
    simp only [centeredMass,he,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_div,sum_const_zero,sub_zero] at c
    rw [←formula,←real_inner_self_eq_norm_sq] at c
    change 161.001 * reference.ref.M f f ≤ reference.ref.q 1 (path s 0) f f at c
    have ch := Pull.change dist_nonneg (small_dist zero_cube hx) (reference.moving s zero_cube hx f)
    rw [dist_zero_right] at ch
    have hm := (reference.model (path s 0)).mass f
    have hr := mul_le_mul_of_nonneg_right (show ‖x‖ ≤ r from hx)
      ((reference.model (path s 0)).pos f)
    unfold r at hr
    change 161*reference.ref.M f f ≤ reference.ref.q 1 (path s x) f f
    linarith only [c,hm,hr,(abs_le.mp ch).1]

def robin (α : ℝ) (p : V) := reference.ref.eigen α p

theorem positive (a : CenterTest false) (b : CenterTest true) :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let P := α⁻¹ • A x
      let R := α⁻¹ • B x
      Chart P ∧ Chart R ∧ P 2 = 0 ∧ 0 < R 2 ∧ DifferentShapes P R ∧
      R 0 * R 1 < P 0 * P 1 ∧
      (∀ i : Fin 3, robin α P i.val = robin α R i.val) ∧
      0.04828627 * α^2 < robin α R 3 - robin α P 3 := by
  apply reference.localized
  intro s x hx
  cases s
  · exact partition a hx
  · exact partition b hx
end
end Robin.Simplex
#print axioms Robin.Simplex.positive

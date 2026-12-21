import TriangleGrad
import ClosedGraph
import Green
/-!
A common reference Sobolev space. The maps into Z are the value, the
two reference derivatives and the three traces. Interior and boundary
L² spaces may be embedded in a common orthogonal sum.
-/
namespace Robin.Tri
open Robin.LocalPair Robin.Poly
noncomputable section
set_option maxHeartbeats 4000000
def rs : Fin 3 → ℝ := ![0,1,-1]
def rt : Fin 3 → ℝ := ![-1,1,0]
def normal (p : V) (i : Fin 3) := grad p (rs i) (rt i)
def ρ (p : V) (i : Fin 3) := ‖normal p i‖
def region : Fin 3 → Region := ![.bottom,.diagonal,.left]

theorem rho_pos {p : V} (h : Chart p) (i : Fin 3) : 0 < ρ p i := by
  have hu := h.1
  have hv := h.2.1
  apply norm_pos_iff.mpr
  intro he
  have e (j : Fin 2) := congrArg (fun u : Vec 2 ℝ => u j) he
  fin_cases i
  · have t := e 1
    simp [normal,grad,two,gx,gy,rs,rt,hv.ne'] at t
  · have t := e 0
    simp [normal,grad,two,gx,gy,rs,rt,hu.ne'] at t
  · have t := e 0
    simp [normal,grad,two,gx,gy,rs,rt,hu.ne'] at t

structure Domain (H Z : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  m : H →L[ℝ] Z
  s : H →L[ℝ] Z
  t : H →L[ℝ] Z
  tr : Fin 3 → H →L[ℝ] Z
  inj : Function.Injective m
  dim : ¬ FiniteDimensional ℝ H
  control : ∀ f, ‖f‖ ≤ ‖m f‖ + ‖s f‖ + ‖t f‖ + ∑ i : Fin 3, ‖tr i f‖
  approx : Compact.Approx m
  val : P → H
  der_s : ∀ a, s (val a) = m (val (ds a))
  der_t : ∀ a, t (val a) = m (val (dt a))
  vol : ∀ a b, inner ℝ (m (val a)) (m (val b)) = moment .bulk a b
  side : ∀ (i : Fin 3) a b, inner ℝ (tr i (val a)) (tr i (val b)) = moment (region i) a b
  dense : Dense (Submodule.span ℝ (Set.range val) : Set H)

namespace Domain
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (d : Domain H Z)

def gram {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (u : H →ₗ[ℝ] Y) :
    Form H where
  toFun f := {
    toFun := fun g => inner ℝ (u f) (u g)
    map_add' := by intros; rw [map_add,inner_add_right]
    map_smul' := by intros; simp [real_inner_smul_right] }
  map_add' := by intros; ext; simp [inner_add_left]
  map_smul' := by intros; ext; simp [real_inner_smul_left]

def gr (p : V) : H →ₗ[ℝ] Vec 2 Z where
  toFun f := grad p (d.s f) (d.t f)
  map_add' := by
    intro f g
    ext i
    fin_cases i <;> simp [grad,gx,gy,two,smul_add]; abel
  map_smul' := by
    intro k f
    rw [map_smul,map_smul,grad_hom,RingHom.id_apply]

def ref : Reference H where
  M := gram d.m.toLinearMap
  K p := gram (d.gr p)
  D p := ∑ i : Fin 3, ρ p i • gram (d.tr i).toLinearMap
  gradient p _ k hk := by
    ext f g
    change inner ℝ (grad (k • p) (d.s f) (d.t f)) (grad (k • p) (d.s g) (d.t g)) =
      (k^2)⁻¹ * inner ℝ (grad p (d.s f) (d.t f)) (grad p (d.s g) (d.t g))
    rw [grad_scale _ _ _ k hk,grad_scale _ _ _ k hk,real_inner_smul_left,real_inner_smul_right]
    ring
  boundary p _ k hk := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ρ,normal,grad_scale _ _ _ k hk,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hk),smul_smul]

theorem form (p : V) (f g : H) : d.ref.q 1 p f g =
    inner ℝ (grad p (d.s f) (d.t f)) (grad p (d.s g) (d.t g)) +
    ∑ i : Fin 3, ρ p i * inner ℝ (d.tr i f) (d.tr i g) := by
  simp only [Reference.q,ref,one_smul,LinearMap.add_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem diag (p : V) (f : H) : d.ref.q 1 p f f =
    ‖grad p (d.s f) (d.t f)‖^2 + ∑ i : Fin 3, ρ p i * ‖d.tr i f‖^2 := by
  simp only [form,real_inner_self_eq_norm_sq]

theorem symmetric (p : V) : Sym (d.ref.q 1 p) := by
  intro f g
  rw [form,form,real_inner_comm]
  exact congrArg (_+·) (Finset.sum_congr rfl fun i _ => by rw [real_inner_comm])

theorem model (p : V) : Model d.ref.M (d.ref.q 1 p) := by
  refine ⟨fun f => ?_,d.symmetric p,fun f => ?_⟩
  · exact real_inner_self_nonneg
  · rw [diag]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (sq_nonneg _))

end Domain
end
end Robin.Tri
#print axioms Robin.Tri.Domain.ref
#print axioms Robin.Tri.Domain.model

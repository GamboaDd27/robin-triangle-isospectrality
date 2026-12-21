import TwoTriangles
/-! Affine image of the reference simplex. Both directions preserve
ambient smoothness. Compute physical first derivatives by the chain rule. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open scoped ContDiff
def affine (p : V) (z : Pt) : Pt := (p 0*z.1+p 2*z.2,p 1*z.2)
def back (p : V) (z : Pt) : Pt := ((z.1-p 2*(z.2/p 1))/p 0,z.2/p 1)
variable {p : V} {u : Pt → ℝ}
theorem undo (hp : Chart p) (z : Pt) : back p (affine p z) = z := by
  have h := hp.1
  have g := hp.2.1
  ext <;> simp [affine,back,mul_div_cancel_left₀ _ g.ne',mul_div_cancel_left₀ _ h.ne']

theorem pull (p : V) (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (u ∘ affine p) :=
  h.comp (by unfold affine; fun_prop)

theorem smooth_both (hp : Chart p) :
    {g | ∃ u : Pt → ℝ, ContDiff ℝ ∞ u ∧ g = u ∘ affine p} =
      {g | ContDiff ℝ ∞ g} := by
  ext g
  constructor
  · rintro ⟨u,h,rfl⟩
    exact pull p h
  · intro h
    change ContDiff ℝ ∞ g at h
    refine ⟨g ∘ back p,h.comp (by unfold back; fun_prop),?_⟩
    ext z
    simp [undo hp]

theorem along_x (p : V) (h : ContDiff ℝ ∞ u) (z : Pt) :
    sx (u ∘ affine p) z = p 0 * sx u (affine p z) := by
  have a := (smooth_jet (pull p h)).dx z.1 z.2
  have e : HasDerivAt (fun s => affine p (s,z.2)) (p 0,0) z.1 := by
    have d := ((hasDerivAt_id' z.1).const_mul (p 0)).add_const (p 2*z.2)
    rw [mul_one] at d
    exact d.prodMk (hasDerivAt_const _ _)
  have b := (h.differentiable (by simp) (affine p z)).hasFDerivAt.comp_hasDerivAt z.1 e
  have t : (p 0,(0:ℝ)) = p 0 • ((1,0) : Pt) := by ext <;> simp
  rw [a.unique b,t,map_smul,smul_eq_mul]
  rfl

theorem along_y (p : V) (h : ContDiff ℝ ∞ u) (z : Pt) :
    sy (u ∘ affine p) z = p 2*sx u (affine p z) + p 1*sy u (affine p z) := by
  have a := (smooth_jet (pull p h)).dy z.1 z.2
  have e : HasDerivAt (fun t => affine p (z.1,t)) (p 2,p 1) z.2 := by
    have d := ((hasDerivAt_id' z.2).const_mul (p 2)).const_add (p 0*z.1)
    have k := (hasDerivAt_id' z.2).const_mul (p 1)
    rw [mul_one] at d k
    exact d.prodMk k
  have b := (h.differentiable (by simp) (affine p z)).hasFDerivAt.comp_hasDerivAt z.2 e
  have t : (p 2,p 1) = p 2 • ((1,0) : Pt) + p 1 • ((0,1) : Pt) := by ext <;> simp
  rw [a.unique b,t,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

theorem physical_derivs (hp : Chart p) (h : ContDiff ℝ ∞ u) :
    px p (sx (u ∘ affine p)) = sx u ∘ affine p ∧
    py p (sx (u ∘ affine p)) (sy (u ∘ affine p)) = sy u ∘ affine p := by
  have h₁ := hp.1
  have h₂ := hp.2.1
  constructor <;> ext z <;>
    simp only [px,py,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Tri.jac,along_x p h,along_y p h,
      Function.comp_apply] <;> field_simp
  ring

theorem matches_smooth (h : ContDiff ℝ ∞ u) (f : H1) (e : Reads .bulk f.val.1 u) :
    Reads .bulk f.val.2.1 (sx u) ∧ Reads .bulk f.val.2.2 (sy u) := by
  obtain ⟨g,k⟩ := smooth_admits h
  have d : f = equiv g := mass_inj (read_unique e k.m)
  rw [d,interior_entries]
  exact ⟨k.x,k.y⟩

theorem physical_input (p : V) (h : ContDiff ℝ ∞ u) :
    ∃ f : H1, Reads .bulk f.val.1 (u ∘ affine p) := by
  obtain ⟨g,k⟩ := smooth_admits (pull p h)
  exact ⟨equiv g,k.m⟩
end
end Robin.Sobolev

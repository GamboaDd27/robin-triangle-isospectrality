import PhysicalChart
/-! Physical area integration in Cartesian coordinates, including the shear.
Edge parameterizations have speed equal to the corresponding side length. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open scoped ContDiff
open intervalIntegral
def integrateT (p : V) (u : Pt → ℝ) :=
  ∫ y in (0:ℝ)..p 1,
    ∫ x in p 2*(y/p 1)..(p 2*(y/p 1)+p 0*(1-y/p 1)), u (x,y)
def arc (i : Fin 3) (s : ℝ) : Pt := ![(s,0),(s,1-s),(0,s)] i
def surface (p : V) (u : Pt → ℝ) :=
  ∑ i : Fin 3, Real.sqrt (sideSq p i) * J (fun s => u (affine p (arc i s))^2)
def formT (α : ℝ) (p : V) (u : Pt → ℝ) :=
  integrateT p (fun z => sx u z ^2) + integrateT p (fun z => sy u z ^2) +
    α * surface p u

variable {p : V} {u : Pt → ℝ}
theorem change_area (hp : Chart p) (u : Pt → ℝ) :
    integrateT p u = (p 0*p 1)*J (density (u ∘ affine p)) := by
  let H (y : ℝ) := ∫ x in p 2*(y/p 1)..(p 2*(y/p 1)+p 0*(1-y/p 1)), u (x,y)
  have inner (t : ℝ) : H (p 1*t) = p 0 * density (u ∘ affine p) t := by
    unfold H
    rw [mul_div_cancel_left₀ _ hp.2.1.ne']
    have g := smul_integral_comp_add_mul (fun x => u (x,p 1*t)) (a:=0) (b:=1)
      (p 0*(1-t)) (p 2*t)
    simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at g
    rw [←g,density,meanF,J,←mul_assoc]
    congr 2
    ext z
    simp only [rowF,atZ,Function.comp_apply,affine,mul_assoc,add_comm]
  have e := smul_integral_comp_mul_left H (a:=0) (b:=1) (p 1)
  simp only [smul_eq_mul,mul_zero,mul_one] at e
  change (∫ y in (0:ℝ)..p 1, H y) = _
  rw [←e]
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul,J]
  ring

theorem change_sq (hp : Chart p) (hu : Continuous u) {g : Z}
    (h : Reads .bulk g (u ∘ affine p)) :
    integrateT p (fun z => u z^2) = (p 0*p 1)*‖g‖^2 := by
  rw [change_area hp,h.bulk (hu.comp (by unfold affine; fun_prop))]
  rfl

theorem side_param (p : V) (h : ContDiff ℝ ∞ u) (f : H1)
    (e : Reads .bulk f.val.1 (u ∘ affine p)) (i : Fin 3) :
    J (fun s => u (affine p (arc i s))^2) = ‖trace i f‖^2 := by
  obtain ⟨a,b,c⟩ := trace_smooth (pull p h) f e
  have hu := h.continuous
  have ha : Continuous (affine p) := by unfold affine; fun_prop
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl | rfl | rfl
  · rw [a.squared,slice _ _ (by unfold baseF; fun_prop)]
    simp [Simplex.top,arc,baseF,J]
  · rw [b.squared,slice _ _ (by unfold hypF; fun_prop)]
    simp [Simplex.top,arc,hypF,J]
  · rw [c.squared,slice _ _ (by unfold sideF; fun_prop)]
    simp [Simplex.top,arc,sideF,J]

theorem physical (α : ℝ) (hp : Chart p) (h : ContDiff ℝ ∞ u) (f : H1)
    (e : Reads .bulk f.val.1 (u ∘ affine p)) :
    integrateT p (fun z => u z^2) = (p 0*p 1)*mass f ∧
    formT α p u = (p 0*p 1)*energy α p f := by
  have hs := smooth_jet h
  obtain ⟨a,b⟩ := matches_smooth (pull p h) f e
  have ax := a.scale (1/p 0)
  have by' := (a.scale (-p 2/(p 0*p 1))).add (b.scale (1/p 1))
  change Reads .bulk _ (px p (sx (u ∘ affine p))) at ax
  change Reads .bulk _ (py p (sx (u ∘ affine p)) (sy (u ∘ affine p))) at by'
  rw [(physical_derivs hp h).1] at ax
  rw [(physical_derivs hp h).2] at by'
  refine ⟨change_sq hp hs.cu e,?_⟩
  have edge : surface p u = (p 0*p 1) *
      ∑ i, Real.sqrt (sideSq p i)/(p 0*p 1)*‖trace i f‖^2 := by
    rw [surface,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [side_param p h f e]
    have a₀ := hp.1
    have a₁ := hp.2.1
    field_simp
  rw [formT,change_sq hp hs.ca ax,change_sq hp hs.cb by',edge,energy]
  ring

theorem exists_physical (α : ℝ) (hp : Chart p) (h : ContDiff ℝ ∞ u) :
    ∃ f : H1, Reads .bulk f.val.1 (u ∘ affine p) ∧
      integrateT p (fun z => u z^2) = (p 0*p 1)*mass f ∧
      formT α p u = (p 0*p 1)*energy α p f := by
  obtain ⟨f,e⟩ := physical_input p h
  exact ⟨f,e,physical α hp h f e⟩
end
end Robin.Sobolev
#print axioms Robin.Sobolev.exists_physical

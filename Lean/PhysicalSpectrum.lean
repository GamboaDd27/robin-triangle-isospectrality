import WeakEquation
import SimpleModes

/-! Robin eigenvalues on the actual open triangles, defined using the
physical weak-derivative graph and the physical mass and boundary forms. -/
namespace Robin.PDE
open Robin.Simplex Robin.Sobolev Robin.Tri Robin.LocalPair
noncomputable section
set_option maxHeartbeats 3000000
variable {p : V} (hp : Chart p) {α L : ℝ}

/-- The spectrum of the physical weak equation is exactly the min–max list.
The nonvanishing test is on the function itself, in L². -/
theorem weak_iff (ha : 0 < α) (L : ℝ) :
    (∃ u : W hp, u.val.1 ≠ 0 ∧ Solves hp α L u) ↔ ∃ j, eigen hp α j = L := by
  simp_rw [eigen_eq hp ha]
  rw [←WeakModes.weak_iff hp ha]
  constructor
  · rintro ⟨u,h,hu⟩
    refine ⟨normalized hp u,?_,(solves_iff hp α L u).mp hu⟩
    intro he
    have e : u = 0 := (normalized hp).injective (he.trans (map_zero _).symm)
    exact h (congrArg (fun v : W hp => v.val.1) e)
  · rintro ⟨f,h,hf⟩
    obtain ⟨u,rfl⟩ := (normalized hp).surjective f
    refine ⟨u,?_,(solves_iff hp α L u).mpr hf⟩
    intro hu
    have e : u = 0 := unique_derivatives hp u 0 hu
    exact h (by rw [e,map_zero])

theorem physical_simple (h : WeakModes.Simple α p L) : Simple hp α L := by
  obtain ⟨f,a,b,c⟩ := h
  obtain ⟨u,rfl⟩ := (normalized hp).surjective f
  refine ⟨u,(mass_eq hp u u).symm.trans a,(solves_iff hp α L u).mpr b,?_⟩
  intro v hv
  obtain ⟨r,hr⟩ := c (normalized hp v) ((solves_iff hp α L v).mp hv)
  exact ⟨r,(normalized hp).injective (hr.trans (map_smul _ _ _).symm)⟩

/-- Physical eigenmodes and both expansion identities on the entire
distributional Sobolev space. -/
structure Modes (α : ℝ) where
  u : ℕ → W hp
  ordered : Monotone (eigen hp α)
  ortho : ∀ i j, massPair hp (u i) (u j) = if i=j then 1 else 0
  weak : ∀ j, Solves hp α (eigen hp α j) (u j)
  parseval : ∀ f, HasSum (fun j => massPair hp f (u j) ^ 2) (massPair hp f f)
  expansion : ∀ f, HasSum (fun j => eigen hp α j * massPair hp f (u j) ^ 2)
    (form hp α f f)

theorem exists_modes (ha : 0 < α) : Nonempty (Modes hp α) := by
  obtain ⟨b⟩ := WeakModes.exists_modes hp ha
  let u := fun j => (normalized hp).symm (b.u j)
  have a (j) : normalized hp (u j) = b.u j := (normalized hp).apply_symm_apply _
  have e (f : W hp) (j) : massPair hp f (u j) =
      WeakModes.massPair (normalized hp f) (b.u j) := by rw [←mass_eq hp,a]
  refine ⟨⟨u,?_,?_,?_,?_,?_⟩⟩
  · rw [show eigen hp α = Cartesian.eigenvalue α p from funext (eigen_eq hp ha)]
    exact b.ordered
  · intro i j
    rw [e,a,b.ortho]
  · intro j
    rw [solves_iff,a,eigen_eq hp ha]
    exact b.weak j
  · intro f
    simp_rw [e f]
    rw [←mass_eq hp]
    exact b.parseval _
  · intro f
    simp_rw [e f,eigen_eq hp ha]
    rw [←form_eq hp]
    exact b.expansion _

/-- The localized pair on the physical distributional domains. -/
theorem localized_pair :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let p := α⁻¹ • A x
      let q := α⁻¹ • B x
      ∃ (hp : Chart p) (hq : Chart q),
        scalene p ∧ scalene q ∧ rightAngled p ∧ acute q ∧
        ¬similar p q ∧ Sobolev.area q < Sobolev.area p ∧
        (∀ i : Fin 3, eigen hp α i.val = eigen hq α i.val) ∧
        0.04828627*α^2 < eigen hq α 3 - eigen hp α 3 ∧
        (∀ i : Fin 4, Simple hp α (eigen hp α i.val) ∧ Simple hq α (eigen hq α i.val)) := by
  obtain ⟨x,hx,h⟩ := WeakModes.weak_pair
  refine ⟨x,hx,fun α ha => ?_⟩
  obtain ⟨a,b,c,d,e,f,g,k,m,n,t⟩ := h α ha
  refine ⟨a,b,c,d,e,f,g,k,?_,?_,?_⟩
  · intro i
    rw [eigen_eq a ha,eigen_eq b ha,m i]
  · rw [eigen_eq a ha,eigen_eq b ha]
    exact n
  · intro i
    rw [eigen_eq a ha,eigen_eq b ha]
    exact ⟨physical_simple a (t i).1,physical_simple b (t i).2⟩

/-- Nonuniqueness for every fixed positive parameter, with complete
physical mode systems and one-dimensional first four eigenspaces. -/
theorem weak_pair (α : ℝ) (ha : 0 < α) :
    ∃ (p q : V) (hp : Chart p) (hq : Chart q),
      scalene p ∧ scalene q ∧ rightAngled p ∧ acute q ∧ ¬similar p q ∧
      Sobolev.area q < Sobolev.area p ∧
      (∀ i : Fin 3, eigen hp α i.val = eigen hq α i.val) ∧
      0.04828627*α^2 < eigen hq α 3 - eigen hp α 3 ∧
      (∀ i : Fin 4, Simple hp α (eigen hp α i.val) ∧ Simple hq α (eigen hq α i.val)) ∧
      Nonempty (Modes hp α) ∧ Nonempty (Modes hq α) := by
  obtain ⟨x,_,h⟩ := localized_pair
  obtain ⟨a,b,c,d,e,f,g,k,m,n,t⟩ := h α ha
  exact ⟨_,_,a,b,c,d,e,f,g,k,m,n,t,exists_modes a ha,exists_modes b ha⟩
end
end Robin.PDE
#check Robin.PDE.weak_pair
#print axioms Robin.PDE.weak_iff
#print axioms Robin.PDE.exists_modes
#print axioms Robin.PDE.localized_pair
#print axioms Robin.PDE.weak_pair

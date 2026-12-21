import MainResult

/-! The Cartesian levels enumerate precisely the eigenvalues of the weak
Robin equation, with a mass-orthonormal sequence of solutions on H¹.
The bilinear form is written in reference coordinates, divided by UV. -/
namespace Robin.WeakModes
open Robin.Simplex Robin.Sobolev Robin.Tri Robin.LocalPair Robin.Cartesian
noncomputable section
set_option maxHeartbeats 5000000

def massPair (f g : H1) := inner ℝ f.val.1 g.val.1
def dx (p : V) (f : H1) := (1/p 0) • f.val.2.1
def dy (p : V) (f : H1) :=
  (-(p 2)/(p 0*p 1)) • f.val.2.1 + (1/p 1) • f.val.2.2

def formPair (α : ℝ) (p : V) (f g : H1) :=
  inner ℝ (dx p f) (dx p g) + inner ℝ (dy p f) (dy p g) +
    α * ∑ i, Real.sqrt (sideSq p i)/(p 0*p 1) * inner ℝ (trace i f) (trace i g)

def Solves (α : ℝ) (p : V) (L : ℝ) (u : H1) : Prop :=
  ∀ v : H1, formPair α p v u = L * massPair v u

theorem form_diag (α : ℝ) (p : V) (u : H1) :
    formPair α p u u = Sobolev.energy α p u := by
  simp only [formPair,dx,dy,real_inner_self_eq_norm_sq,Sobolev.energy]

theorem mass_pos {u : H1} (hu : u ≠ 0) : 0 < massPair u u := by
  have h : u.val.1 ≠ 0 := fun e => hu (mass_inj e)
  rw [massPair,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

theorem form_sym (α : ℝ) (p : V) (u v : H1) :
    formPair α p u v = formPair α p v u := by
  unfold formPair
  rw [real_inner_comm (dx p u),real_inner_comm (dy p u)]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by rw [real_inner_comm]

variable {p : V} {α L : ℝ}

theorem transport (hp : Chart p) (α : ℝ) (u v : Space) :
    formPair α p (equiv u) (equiv v) = reference.ref.q α p u v := by
  simp only [formPair,dx,dy,interior_entries,trace_eq,side_eq hp,Reference.q,Domain.ref,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  change _ = inner ℝ (grad p (proj 1 u) (proj 2 u)) (grad p (proj 1 v) (proj 2 v)) +
    α * ∑ i, ρ p i * inner ℝ (edge i u) (edge i v)
  rw [grad,grad,two_inner]
  rfl

structure Modes (α : ℝ) (p : V) where
  u : ℕ → H1
  ordered : Monotone (eigenvalue α p)
  ortho : ∀ i j, massPair (u i) (u j) = if i=j then 1 else 0
  weak : ∀ j, Solves α p (eigenvalue α p j) (u j)
  parseval : ∀ f, HasSum (fun j => massPair f (u j) ^ 2) (massPair f f)
  expansion : ∀ f, HasSum (fun j => eigenvalue α p j * massPair f (u j) ^ 2)
    (formPair α p f f)

theorem exists_modes (hp : Chart p) (ha : 0 < α) : Nonempty (Modes α p) := by
  obtain ⟨μ,⟨b⟩⟩ := spectrum hp ha
  have eq : eigenvalue α p = μ :=
    funext fun j => (agreement hp ha j).trans (b.minmax j)
  refine ⟨⟨fun j => equiv (b.φ j),eq.symm ▸ b.ordered,b.ortho,?_,?_,?_⟩⟩
  · intro j v
    obtain ⟨w,rfl⟩ := equiv.surjective v
    rw [transport hp,eq]
    exact b.weak w j
  · intro f
    obtain ⟨g,rfl⟩ := equiv.surjective f
    exact b.mass g
  · intro f
    obtain ⟨g,rfl⟩ := equiv.surjective f
    rw [transport hp,eq]
    exact b.energy g

theorem Modes.detect (b : Modes α p) {f : H1} (h : ∀ j, massPair f (b.u j) = 0) :
    f = 0 := by
  by_contra ne
  have z := b.parseval f
  simp only [h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at z
  exact (mass_pos ne).ne' (z.unique hasSum_zero)

theorem Modes.orthogonal (b : Modes α p) {f : H1} (hf : Solves α p L f)
    {j : ℕ} (hj : eigenvalue α p j ≠ L) : massPair f (b.u j) = 0 := by
  have e := b.weak j f
  rw [form_sym,hf] at e
  have c : massPair (b.u j) f = massPair f (b.u j) := real_inner_comm _ _
  rw [c] at e
  exact (mul_eq_zero.mp (show (eigenvalue α p j - L) * massPair f (b.u j) = 0 by
    rw [sub_mul,←e,sub_self])).resolve_left (sub_ne_zero.mpr hj)

/-- There are no missing eigenvalues of the weak Robin equation. -/
theorem weak_iff (hp : Chart p) (ha : 0 < α) (L : ℝ) :
    (∃ f : H1, f ≠ 0 ∧ Solves α p L f) ↔ ∃ j, eigenvalue α p j = L := by
  obtain ⟨b⟩ := exists_modes hp ha
  constructor
  · rintro ⟨f,ne,h⟩
    by_contra! hm
    exact ne (b.detect fun j => b.orthogonal h (hm j))
  · rintro ⟨j,rfl⟩
    refine ⟨b.u j,?_,b.weak j⟩
    intro he
    have z := b.ortho j j
    simp [he,massPair] at z

/-- An isolated index has a one-dimensional weak eigenspace. -/
def Simple (α : ℝ) (p : V) (L : ℝ) :=
  ∃ f : H1, massPair f f = 1 ∧ Solves α p L f ∧
    ∀ g : H1, Solves α p L g → ∃ c : ℝ, g = c • f

theorem simple_of_unique (hp : Chart p) (ha : 0 < α) (i : ℕ)
    (h : ∀ j, j ≠ i → eigenvalue α p j ≠ eigenvalue α p i) :
    Simple α p (eigenvalue α p i) := by
  obtain ⟨b⟩ := exists_modes hp ha
  refine ⟨b.u i,by simpa using b.ortho i i,b.weak i,?_⟩
  intro g hg
  refine ⟨massPair g (b.u i),sub_eq_zero.mp (b.detect ?_)⟩
  intro j
  have aux (c : ℝ) (v : H1) :
      massPair (g - c • b.u i) v = massPair g v - c * massPair (b.u i) v :=
    by
      change inner ℝ (g.val.1 - c • (b.u i).val.1) v.val.1 = _
      rw [inner_sub_left,real_inner_smul_left]
      rfl
  rw [aux,b.ortho]
  by_cases e : j = i
  · simp [e]
  · simp [Ne.symm e,b.orthogonal hg (h j e)]

end
end Robin.WeakModes
#print axioms Robin.WeakModes.exists_modes
#print axioms Robin.WeakModes.weak_iff
#print axioms Robin.WeakModes.simple_of_unique

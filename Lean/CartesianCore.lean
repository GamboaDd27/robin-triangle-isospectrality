import DenseFrames
/-! Trial families on the physical triangle, with ordinary Cartesian
derivatives, iterated integrals and values on its perimeter. -/
namespace Robin.Cartesian
open Robin.Sobolev Robin.Simplex Robin.Section Robin.Tri Robin.LocalPair Robin.DenseFrames
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 5000000

def total {n : ℕ} (U : Fin n → Pt → ℝ) (c : Fin n → ℝ) (z : Pt) := ∑ i, c i * U i z

def levels (α : ℝ) (p : V) (k : ℕ) : Set ℝ :=
  {L | ∃ U : Fin (k+1) → Pt → ℝ, (∀ i, ContDiff ℝ ∞ (U i)) ∧
    ∀ c : Fin (k+1) → ℝ, ‖c‖ = 1 →
      let m := integrateT p (fun z => total U c z ^ 2)
      0 < m ∧ formT α p (total U c) < L*m}

/-- Smooth Rayleigh–Ritz characterization. Index zero is the first eigenvalue. -/
def eigenvalue (α : ℝ) (p : V) (k : ℕ) := sInf (levels α p k)

def linked (p : V) (g : Space) (u : Pt → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ Reads .bulk (proj 0 g) (u ∘ affine p)

variable {p : V} {u v : Pt → ℝ} {x y : Space} {k : ℕ}
theorem linked.zero (p : V) : linked p 0 (fun _ => 0) := by
  constructor
  · exact contDiff_const
  · rw [map_zero]
    have e : (supportR .bulk).indicator ((fun _ : Pt => (0:ℝ)) ∘ affine p) =
        (0 : Pt → ℝ) := by
      ext z
      by_cases h : z ∈ supportR .bulk <;> simp [h]
    rw [Reads,e]
    exact MeasureTheory.Lp.coeFn_zero _ _ _

theorem linked.add (a : linked p x u) (b : linked p y v) :
    linked p (x+y) (fun z => u z+v z) := by
  refine ⟨a.1.add b.1,?_⟩
  rw [map_add]
  exact a.2.add b.2

theorem linked.scale (a : linked p x u) (r : ℝ) :
    linked p (r • x) (fun z => r*u z) := by
  refine ⟨contDiff_const.mul a.1,?_⟩
  rw [map_smul]
  exact a.2.scale r

theorem linked.total {X : Fin (k+1) → Space} {U : Fin (k+1) → Pt → ℝ}
    (h : ∀ i, linked p (X i) (U i)) (c : Fin (k+1) → ℝ) :
    linked p (comb X c) (Cartesian.total U c) := by
  unfold comb Cartesian.total
  induction (Finset.univ : Finset (Fin (k+1))) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact linked.zero p
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).scale (c i)).add ih

theorem linked.trial (p : V) (h : ContDiff ℝ ∞ u) : ∃ x, linked p x u := by
  obtain ⟨g,k⟩ := smooth_admits (pull p h)
  exact ⟨g,h,k.m⟩

theorem linked.dense (hp : Chart p) : Dense {x | ∃ u, linked p x u} := by
  refine Dense.mono (s₁:=(core : Set Space)) ?_ Simplex.dense
  intro f hf
  obtain ⟨n,hn⟩ := polynomial hf
  clear hf
  induction hn using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,j,_,rfl⟩ := h
    have hm : mon i j ∈ {g | ContDiff ℝ ∞ g} := mon_smooth i j
    rw [←smooth_both hp] at hm
    obtain ⟨u,h,e⟩ := hm
    exact ⟨u,h,e ▸ (showMon i j).val⟩
  | zero => exact ⟨_,linked.zero p⟩
  | add x y _ _ h g =>
    obtain ⟨_,h⟩ := h
    obtain ⟨_,g⟩ := g
    exact ⟨_,h.add g⟩
  | smul r x _ h =>
    obtain ⟨_,h⟩ := h
    exact ⟨_,h.scale r⟩

theorem trial_eq (α : ℝ) (hp : Chart p) (h : linked p x u) :
    integrateT p (fun z => u z^2) = p 0*p 1*reference.ref.M x x ∧
      formT α p u = p 0*p 1*reference.ref.q α p x x := by
  have e := physical α hp h.1 (equiv x) h.2
  rwa [mass_eq,energy_eq α hp] at e

theorem compare {α L : ℝ} (hp : Chart p) {X : Fin (k+1) → Space}
    {U : Fin (k+1) → Pt → ℝ} (h : ∀ i, linked p (X i) (U i)) :
    Below reference.ref.M (reference.ref.q α p) X L ↔
    ∀ c : Fin (k+1) → ℝ, ‖c‖ = 1 →
      let m := integrateT p (fun z => total U c z ^ 2)
      0 < m ∧ formT α p (total U c) < L*m := by
  unfold Below
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  obtain ⟨m,q⟩ := trial_eq α hp (linked.total h c)
  have hj : 0 < p 0*p 1 := jp hp
  dsimp only
  rw [m,q,mul_pos_iff_of_pos_left hj,mul_left_comm L (p 0*p 1),mul_lt_mul_iff_right₀ hj]
end
end Robin.Cartesian

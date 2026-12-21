import WeakModes
/-! Isolation and weak simplicity for both entire three-parameter boxes. -/
namespace Robin.WeakModes
open Robin.Simplex Robin.Sobolev Robin.Tri Robin.LocalPair Robin.Cartesian
open Robin.LocalPair.Numeric
noncomputable section
set_option maxHeartbeats 5000000

def tol (i : Fin 4) : ℝ := if i = 3 then 0.000015 else 0.00001

theorem window {μ : ℕ → ℝ} {s : Bool} (b : Side μ s) (i : Fin 4) :
    |μ i.val - center s i| < tol i := by
  have d := quadratic (K:=13) (b.expand i) (by norm_num)
    (by unfold budget; split <;> norm_num)
  change |(b.mode i).q - μ i.val| ≤ 13*(eps i)^2 at d
  have e := (b.mode i).base
  have c := (b.mode i).change
  have m := (b.mode i).max
  rw [abs_le] at d e c
  rw [abs_lt]
  unfold eps at d
  unfold LocalPair.top at m
  unfold tol
  unfold r at c
  by_cases h : i = 3
  · rw [ite_eq_left h] at d m ⊢
    constructor <;> linarith only [d,e,c,m]
  · rw [ite_eq_right h] at d m ⊢
    constructor <;> linarith only [d,e,c,m]

theorem isolated {μ : ℕ → ℝ} {s : Bool} (b : Side μ s) (i : Fin 4) (j : ℕ)
    (hj : j ≠ i.val) : μ j ≠ μ i.val := by
  intro e
  have g := b.gap i j hj
  rw [e] at g
  linarith only [g,(budgets s i).1,b.hits i]

variable {α : ℝ} {x : V}

theorem scaled (s : Bool) (hx : x ∈ Cube) (ha : 0 < α) (k : ℕ) :
    eigenvalue α (α⁻¹ • path s x) k = α^2 * reference.ref.eigen 1 (path s x) k := by
  have hp := path_chart s hx
  rw [agreement (chart_scale hp (inv_pos.mpr ha)) ha]
  let a := reference.realize s (fun _ ht => partition ((byDegree s).mpr
    (Section.all_degrees s)) ht)
  exact reference.ref.dilate ha hp (a.basis x hx) k

/-- Both boxes, for every fixed positive parameter. The first four eigenspaces
are lines. The fifth and all later eigenvalues lie above the four windows. -/
theorem uniform (s : Bool) (hx : x ∈ Cube) (ha : 0 < α) :
    let p := α⁻¹ • path s x
    (∀ i : Fin 4, Simple α p (eigenvalue α p i.val) ∧
        |eigenvalue α p i.val - α^2 * center s i| < α^2 * tol i) ∧
    (∀ j : ℕ, 4 ≤ j → 161 * α^2 ≤ eigenvalue α p j) := by
  dsimp only
  let a := reference.realize s (fun _ ht => partition ((byDegree s).mpr
    (Section.all_degrees s)) ht)
  have b := a.family.side x hx
  have hα := sq_pos_of_pos ha
  constructor
  · intro i
    constructor
    · apply simple_of_unique (chart_scale (path_chart s hx) (inv_pos.mpr ha)) ha
      intro j hj
      rw [scaled s hx ha,scaled s hx ha]
      exact fun h => isolated b i j hj (mul_left_cancel₀ hα.ne' h)
    · rw [scaled s hx ha,←mul_sub,abs_mul,abs_of_pos hα]
      exact mul_lt_mul_of_pos_left (window b i) hα
  · intro j hj
    rw [scaled s hx ha,mul_comm 161]
    exact mul_le_mul_of_nonneg_left ((fifth b.mono b.slices).trans (b.mono hj)) hα.le

/-- The same localized pair with actual one-dimensional weak eigenspaces. -/
theorem weak_pair :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let p := α⁻¹ • A x
      let q := α⁻¹ • B x
      Chart p ∧ Chart q ∧ scalene p ∧ scalene q ∧
      rightAngled p ∧ acute q ∧ ¬similar p q ∧ Sobolev.area q < Sobolev.area p ∧
      (∀ i : Fin 3, eigenvalue α p i.val = eigenvalue α q i.val) ∧
      0.04828627*α^2 < eigenvalue α q 3 - eigenvalue α p 3 ∧
      (∀ i : Fin 4, Simple α p (eigenvalue α p i.val) ∧
                     Simple α q (eigenvalue α q i.val)) := by
  obtain ⟨x,hx,h⟩ := Cartesian.localized_pair
  refine ⟨x,hx,fun α ha => ?_⟩
  obtain ⟨p,q,a,b,c,d,e,f,g,k⟩ := h α ha
  exact ⟨p,q,a,b,c,d,e,f,g,k,fun i =>
    ⟨((uniform false hx ha).1 i).1,((uniform true hx ha).1 i).1⟩⟩

end
end Robin.WeakModes
#check Robin.WeakModes.weak_pair
#print axioms Robin.WeakModes.uniform
#print axioms Robin.WeakModes.weak_pair

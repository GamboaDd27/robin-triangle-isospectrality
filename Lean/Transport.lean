import Strips
/-!
From finite spectral test identities to a bound on the entire spectral series.
The form residual is split into the old flux residual and the change of the
form. No bound on a shifted infinite sum is taken as input.
-/
namespace Robin.LocalPair
open Finset
noncomputable section
set_option maxHeartbeats 3000000

def eta (i : Fin 4) : ℝ := if i=3 then 0.0000081 else 0.0000043
def eps (i : Fin 4) : ℝ := if i=3 then 0.00002 else 0.0000054
def top (i : Fin 4) : ℝ := if i=3 then 145 else 86
def budget (i : Fin 4) : ℝ := if i=3 then 12 else 3.9

def center (side : Bool) (i : Fin 4) : ℝ :=
  if i=0 then 16.5696982199979 else
  if i=1 then (if side then 43.8864549147909 else 43.8864549147910) else
  if i=2 then 85.8529581484320 else
  if side then 144.6351100132519 else 144.5867947325773

theorem center_bound (a : Bool) (i : Fin 4) :
    center a i + 0.000000000001 ≤ top i ∧ center a i + 4 ≤ 235 ∧
    eps i ^ 2 ≤ (1/25000 : ℝ)^2 := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> cases a <;> norm_num [center,top,eps]

theorem combine (i : Fin 4) (s h u v m p : ℝ) (h0 : 0 ≤ h)
    (hm : 0.999 ≤ m) (hp : p ≤ top i)
    (hres : m*u^2 ≤ eta i^2 * h) (hmove : v^2 ≤ (10*r)^2*p*h)
    (hc : (1-10*r)*h ≤ s) (he : s=u+v) : s ≤ eps i^2 := by
  have hu : 0.999*u^2 ≤ eta i^2 * h :=
    (mul_le_mul_of_nonneg_right hm (sq_nonneg u)).trans hres
  have hv : v^2 ≤ (10*r)^2*top i*h := hmove.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) h0)
  have hs : s^2 ≤ eps i^2*s := by
    have hsq : s^2 ≤ 1.2*u^2+6*v^2 := by
      rw [he]
      nlinarith [sq_nonneg (u-5*v)]
    by_cases hi : i = 3 <;>
      norm_num [eta,eps,r,top,hi] at hu hv hc ⊢ <;> linarith only [hsq,hu,hv,hc,h0]
  by_cases hi : 0 < s
  · rw [sq] at hs
    exact le_of_mul_le_mul_right hs hi
  · exact (le_of_not_gt hi).trans (sq_nonneg _)

-- s is the index of the center triangle (false for A, true for B).
-- z is the spectral sequence of the normalized witness at a given d.
-- h is the squared center energy norm of a finite test. u is the centered
-- weak residual, v the change in the form on witness and test.
structure Trial (μ : ℕ → ℝ) (s : Bool) (i : Fin 4) where
  z : ℕ → ℝ
  m : ℝ
  p : ℝ
  q : ℝ
  ell : ℝ
  mass : HasSum (fun j => z j ^ 2) 1
  energy : HasSum (fun j => μ j * z j ^ 2) q
  size : 0.999 ≤ m
  base : |p-center s i| ≤ 0.000000000001
  change : |q-p| ≤ 10*r*p
  linear : |q-p-ell| ≤ 100*r^2*p
  test : ∀ (n : ℕ) (c : ℕ → ℝ), ∃ h u v : ℝ, 0 ≤ h ∧
    m*u^2 ≤ eta i^2*h ∧ v^2 ≤ (10*r)^2*p*h ∧
    (1-10*r)*h ≤ ∑ j ∈ range n, (μ j+4)*(c j)^2 ∧
    ∑ j ∈ range n, (μ j-center s i)*z j*c j = u+v

variable {μ : ℕ → ℝ} {s : Bool} {i : Fin 4}
theorem Trial.max (d : Trial μ s i) : d.p ≤ top i := by
  linarith [(abs_le.mp d.base).2,(center_bound s i).1]

theorem finite_dual (hp : ∀ j, 0 < μ j+4) (d : Trial μ s i) (n : ℕ) :
    ∑ j ∈ range n, remSq μ d.z (center s i) 4 j ≤ eps i^2 := by
  let c (j : ℕ) := (μ j-center s i)*d.z j/(μ j+4)
  have h1 (j : ℕ) : (μ j+4)*c j^2 = remSq μ d.z (center s i) 4 j := by
    have h := (hp j).ne'
    unfold c remSq
    field_simp
  have h2 (j : ℕ) : (μ j-center s i)*d.z j*c j = remSq μ d.z (center s i) 4 j := by
    have h := (hp j).ne'
    unfold c remSq
    field_simp
  obtain ⟨h,u,v,hn,hu,hv,hm,eq⟩ := d.test n c
  simp_rw [h1] at hm
  simp_rw [h2] at eq
  exact combine i _ h u v _ _ hn d.size d.max hu hv hm eq

theorem dual (hp : ∀ j, 0 < μ j+4) (d : Trial μ s i) :
    Summable (remSq μ d.z (center s i) 4) ∧
    ∑' j, remSq μ d.z (center s i) 4 j ≤ eps i^2 := by
  have h0 (j : ℕ) : 0 ≤ remSq μ d.z (center s i) 4 j := by
    have h := hp j
    unfold remSq
    positivity
  exact ⟨summable_of_sum_range_le h0 (finite_dual hp d),
    Real.tsum_le_of_sum_range_le h0 (finite_dual hp d)⟩

theorem inclusion (hp : ∀ j, 0 < μ j+4) (d : Trial μ s i) :
    ∃ j, |μ j-center s i| < 1/100 := by
  obtain ⟨hs,hr⟩ := dual hp d
  exact near_mode hp (center_bound s i).2.1 d.mass.summable
    (by rw [d.mass.tsum_eq]; norm_num) hs (hr.trans (center_bound s i).2.2)

theorem Trial.subtract (d : Trial μ s i) (a : ℝ) :
    Summable (fun j => ‖(μ j-a)*(d.z j)^2‖) ∧
    d.q-a = ∑' j, (μ j-a)*(d.z j)^2 := by
  have v := (d.energy.sub (d.mass.mul_left a))
  simp only [mul_one,← sub_mul] at v
  exact ⟨by simpa only [Real.norm_eq_abs] using v.summable.abs,v.tsum_eq.symm⟩

end
end Robin.LocalPair
#print axioms Robin.LocalPair.dual

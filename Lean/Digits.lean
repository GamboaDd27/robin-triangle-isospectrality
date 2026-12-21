import Packing
import Robin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
/-! A balanced digit at position n+1. The lower digits are bounded in
absolute value, so the same argument works for signed convolutions. -/
namespace Robin.Poly
open Finset
set_option maxHeartbeats 5000000
def Digit (n : ℕ) (b x v r : ℤ) : Prop :=
  |v| ≤ r ∧ ∃ t : ℤ, |x - (v + t*b)*b^(n+1)| ≤ r*b^n

namespace Digit
variable {n : ℕ} {b x y v w r s : ℤ}

theorem zero : Digit n b 0 0 0 := by
  refine ⟨by simp,0,by simp⟩

theorem add (h : Digit n b x v r) (k : Digit n b y w s) :
    Digit n b (x+y) (v+w) (r+s) := by
  obtain ⟨p,t,ht⟩ := h
  obtain ⟨q,u,hu⟩ := k
  refine ⟨(abs_add_le _ _).trans (add_le_add p q),t+u,?_⟩
  rw [show x+y-(v+w+(t+u)*b)*b^(n+1) =
    (x-(v+t*b)*b^(n+1))+(y-(w+u*b)*b^(n+1)) by ring,add_mul r s]
  exact (abs_add_le _ _).trans (add_le_add ht hu)

theorem scale (h : Digit n b x v r) (a : ℤ) :
    Digit n b (a*x) (a*v) (|a| *r) := by
  obtain ⟨p,t,ht⟩ := h
  refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left p (abs_nonneg _),a*t,?_⟩
  rw [show a*x-(a*v+a*t*b)*b^(n+1) = a*(x-(v+t*b)*b^(n+1)) by ring,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem aggregate {α : Type} (l : List α) (f g u : α → ℤ)
    (h : ∀ a ∈ l, Digit n b (f a) (g a) (u a)) :
    Digit n b (l.map f).sum (l.map g).sum (l.map u).sum := by
  induction l with
  | nil => simpa using (zero (n:=n) (b:=b))
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a (by simp)).add (ih (fun t ht => h t (by simp [ht])))

theorem total (s : Finset ℕ) (f g u : ℕ → ℤ)
    (h : ∀ a ∈ s, Digit n b (f a) (g a) (u a)) :
    Digit n b (∑ a ∈ s, f a) (∑ a ∈ s, g a) (∑ a ∈ s, u a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n:=n) (b:=b))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (by simp)).add (ih fun t ht => h t (by simp [ht]))

theorem unit_power (hb : 1 ≤ b) {j : ℕ} :
    Digit n b (b^j) (if j=n+1 then 1 else 0) 1 := by
  split
  · next h => subst j; exact ⟨by simp,0,by simp; positivity⟩
  · next h =>
    refine ⟨by simp,?_,?_⟩
    · exact if j≤n then 0 else b^(j-(n+2))
    · split
      · next g =>
        simp only [zero_mul,add_zero,sub_zero,one_mul]
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ hb g
      · next g =>
        rw [zero_add,←pow_succ,←pow_add,show j-(n+2)+1+(n+1)=j by omega,sub_self,abs_zero]
        positivity

theorem readout (h : Digit n b x v r) {k : ℤ} (hk : 0 < k) (hb : b=2*k) (small : r < k) :
    ((x+b^n*k+b^(n+1)*k)/b^(n+1)) % b - k = v := by
  obtain ⟨p,t,ht⟩ := h
  have bp : 0 < b := by omega
  have rr := mul_lt_mul_of_pos_right small (show 0 < b^n by positivity)
  have hr : |x-(v+t*b)*b^(n+1)| < k*b^n := ht.trans_lt rr
  have eq : b^(n+1) = 2*(k*b^n) := by rw [pow_succ]; rw [show b^n*b=2*(k*b^n) by rw [hb];ring]
  have hh : (x+b^n*k+b^(n+1)*k)/b^(n+1) = (v+k+t*b) := by
    apply (Int.ediv_eq_iff_of_pos (by positivity : 0 < b^(n+1))).mpr
    have pp : b^(n+1) = 2*(k*b^n) := eq
    rw [abs_lt] at hr
    constructor <;> linarith only [hr,pp]
  rw [hh,Int.add_mul_emod_self_right]
  rw [abs_le] at p
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end Digit
end Robin.Poly

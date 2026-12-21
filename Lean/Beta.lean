import Rows
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Real integrals of the monomials on the unit simplex and its three
parametrized edges. The constant multiplier for all moments is 90!. -/
namespace Robin.Poly
open intervalIntegral Region
set_option maxHeartbeats 5000000
noncomputable section
def probe (r : Region) (f : ℝ → ℝ → ℝ) : ℝ :=
  match r with
  | bulk => ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), f x y
  | bottom => ∫ x in (0:ℝ)..1, f x 0
  | diagonal => ∫ x in (0:ℝ)..1, f x (1-x)
  | left => ∫ y in (0:ℝ)..1, f 0 y

theorem ipower (i : ℕ) (b : ℝ) :
    (∫ x in (0:ℝ)..b, x^i) = b^(i+1)/((i:ℝ)+1) := by
  have h (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) b) :
      HasDerivAt (fun z : ℝ => z^(i+1)/((i:ℝ)+1)) (x^i) x := by
    convert (hasDerivAt_pow (i+1) x).div_const ((i:ℝ)+1) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
  simpa only [zero_pow (Nat.succ_ne_zero i),zero_div,sub_zero] using
    integral_eq_sub_of_hasDerivAt h ((continuous_id.pow i).intervalIntegrable _ _)

def beta (i j : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x^i*(1-x)^j

theorem recursion (i j : ℕ) :
    ((i:ℝ)+1)*beta i (j+1) = ((j:ℝ)+1)*beta (i+1) j := by
  let f := fun x : ℝ => ((i:ℝ)+1)*(x^i*(1-x)^(j+1))
  let g := fun x : ℝ => ((j:ℝ)+1)*(x^(i+1)*(1-x)^j)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun z : ℝ => z^(i+1)*(1-z)^(j+1)) (f x-g x) x := by
    have p := (hasDerivAt_pow (i+1) x).mul (((hasDerivAt_id' x).const_sub 1).pow (j+1))
    convert p using 1
    simp only [f,g,Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have e := integral_eq_sub_of_hasDerivAt h
    ((hf.sub hg).intervalIntegrable _ _)
  change (∫ x in (0:ℝ)..1, f x-g x) = _ at e
  rw [integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at e
  unfold f g at e
  rw [integral_const_mul,integral_const_mul] at e
  simp only [sub_self,zero_pow (Nat.succ_ne_zero j),zero_pow (Nat.succ_ne_zero i),mul_zero,
    zero_mul] at e
  exact sub_eq_zero.mp e

theorem f_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ]

theorem fp (n : ℕ) : 0 < (fac n:ℝ) := by
  rw [f_eq]; exact_mod_cast Nat.factorial_pos n

theorem beta_eval (i j : ℕ) : beta i j = (fac i:ℝ)*fac j/fac (i+j+1) := by
  induction j generalizing i with
  | zero =>
    simp only [beta,pow_zero,mul_one,ipower,one_pow,fac,Nat.cast_mul,Nat.cast_one,
      Nat.cast_add]
    have := fp i
    field_simp
  | succ j ih =>
    have z := recursion i j
    rw [ih,show i+1+j+1=i+(j+1)+1 by omega] at z
    apply mul_left_cancel₀ (by positivity : (i:ℝ)+1 ≠ 0)
    rw [z,show fac (i+1)=(i+1)*fac i by rfl,show fac (j+1)=(j+1)*fac j by rfl]
    push_cast
    ring

theorem wt (k : ℕ) (h : k ∣ common) :
    ((common/k:ℕ):ℝ) = (common:ℝ)/k := by
  have cp : 0 < common := by rw [common,f_eq]; exact Nat.factorial_pos _
  have kp : 0 < k := Nat.pos_of_dvd_of_pos h cp
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast Nat.div_mul_cancel h

theorem monomial (r : Region) (i j : ℕ) (h : i+j ≤ 88) :
    probe r (fun x y => x^i*y^j) = (weight r (i+89*j):ℝ)/common := by
  have e : (i+89*j)%89=i := by omega
  have f : (i+89*j)/89=j := by omega
  have cp : 0 < (common:ℝ) := fp 90
  have divf (n : ℕ) (hn : n≤90) : fac n ∣ common := by
    rw [common,f_eq,f_eq]; exact Nat.factorial_dvd_factorial hn
  have divn (n : ℕ) (hp : 0<n) (hn : n≤90) : n ∣ common := by
    rw [common,f_eq]; exact Nat.dvd_factorial hp hn
  simp only [weight,e,f,ite_eq_left h]
  cases r with
  | bulk =>
    simp only [probe,integral_const_mul,ipower,← mul_div_assoc,integral_div]
    rw [show (∫ x in (0:ℝ)..1, x^i*(1-x)^(j+1))= beta i (j+1) from rfl,beta_eval]
    rw [show fac (j+1)=(j+1)*fac j by rfl,show i+(j+1)+1=i+j+2 by omega]
    push_cast
    rw [wt _ (divf _ (by omega))]
    field_simp
  | diagonal =>
    change beta i j = _
    rw [beta_eval]
    push_cast
    rw [wt _ (divf _ (by omega))]
    field_simp
  | bottom =>
    by_cases z : j=0
    · subst j
      simp only [probe,pow_zero,mul_one,ipower,one_pow,ite_true]
      rw [wt _ (divn _ (by omega) (by omega))]
      push_cast; field_simp
    · simp [probe,zero_pow z,z]
  | left =>
    by_cases z : i=0
    · subst i
      simp only [probe,pow_zero,one_mul,ipower,one_pow,ite_true]
      rw [wt _ (divn _ (by omega) (by omega))]
      push_cast; field_simp
    · simp [probe,zero_pow z,z]
end
end Robin.Poly
#print axioms Robin.Poly.monomial

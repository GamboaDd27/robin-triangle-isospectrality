import Simplex
/-! Monomials give an unbounded trace-to-mass ratio. -/
namespace Robin.Simplex
open Robin.Poly
noncomputable section
set_option maxHeartbeats 1000000

def xp (n : ℕ) : P := [List.replicate n 0 ++ [(denom:ℤ)]]

theorem power (n : ℕ) (x y : ℝ) : poly (xp n) x y = x^n := by
  have main (i : ℕ) : eval (rowTerms i 0 (List.replicate n 0 ++ [(denom:ℤ)])) x y =
      x^(i+n) := by
    induction n generalizing i with
    | zero => simp [rowTerms,eval,unitTerm,denom]
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,rowTerms]
      change unitTerm ⟨i,0,0⟩ x y + eval (rowTerms (i+1) 0 (List.replicate n 0 ++ [(denom:ℤ)])) x y = _
      rw [ih,show i+1+n=i+(n+1) by omega]
      simp [unitTerm]
  simpa [poly,terms,termsAt,xp] using main 0

theorem power_mass (n : ℕ) :
    ‖put .bulk (xp n)‖^2 = 1/(((n:ℝ)+n+1)*(n+n+2)) := by
  rw [←real_inner_self_eq_norm_sq,pairing,moment]
  have he : poly (xp n)*poly (xp n) = fun x y => x^(n+n)*y^0 := by
    ext x y
    simp [power,pow_add]
  rw [he,simple_bulk]
  simp only [fac,Nat.cast_one,Nat.cast_mul,Nat.cast_add]
  have h := fp (n+n)
  field_simp
  ring

theorem power_edge (n : ℕ) :
    ‖put .bottom (xp n)‖^2 = 1/((n:ℝ)+n+1) := by
  rw [←real_inner_self_eq_norm_sq,pairing,moment]
  simp only [probe,Pi.mul_apply,power,←pow_add,ipower,one_pow,Nat.cast_add]

end
end Robin.Simplex
#print axioms Robin.Simplex.power_mass

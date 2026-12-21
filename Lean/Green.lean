import Derivatives
/-! Integration by parts on the reference simplex, for arbitrary polynomial arrays.
The test degree is unrestricted. The s identity uses symmetry of the simplex. -/
namespace Robin.Poly
open intervalIntegral Region
noncomputable section
set_option maxHeartbeats 3000000

def swap (f : Fn) : Fn := fun x y => f y x
structure Both (f : Fn) : Prop where
  reg : Regular f
  rev : Regular (swap f)
  bulk_eq : probe bulk (swap f) = probe bulk f
  diag_eq : probe diagonal (swap f) = probe diagonal f

theorem Both.add {f g : Fn} (a : Both f) (b : Both g) : Both (f+g) := by
  have h : swap (f+g) = swap f + swap g := rfl
  refine ⟨a.reg.plus b.reg,a.rev.plus b.rev,?_,?_⟩
  · rw [h,probe_add _ a.rev b.rev,probe_add _ a.reg b.reg,a.bulk_eq,b.bulk_eq]
  · rw [h,probe_add _ a.rev b.rev,probe_add _ a.reg b.reg,a.diag_eq,b.diag_eq]

theorem both_zero : Both 0 := by
  have h := (Represents.zero bulk).reg
  exact ⟨h,h,rfl,rfl⟩

theorem simple_bulk (i j : ℕ) :
    probe bulk (fun x y => x^i*y^j) = (fac i:ℝ)*fac j/fac (i+j+2) := by
  simp only [probe,integral_const_mul,ipower,← mul_div_assoc,integral_div]
  rw [show (∫ x in (0:ℝ)..1, x^i*(1-x)^(j+1))= beta i (j+1) from rfl,beta_eval]
  rw [show fac (j+1)=(j+1)*fac j by rfl,show i+(j+1)+1=i+j+2 by omega]
  push_cast
  field_simp

theorem both_mono (i j : ℕ) (c : ℝ) : Both (fun x y => c*(x^i*y^j)) := by
  have h (m n : ℕ) : Regular (fun x y => c*(x^m*y^n)) := by
    constructor
    · fun_prop
    · simp only [integral_const_mul,ipower]
      fun_prop
  have e : swap (fun x y => c*(x^i*y^j)) = fun x y => c*(x^j*y^i) := by
    funext x y
    exact congrArg (c*·) (mul_comm _ _)
  refine ⟨h i j,e.symm ▸ h j i,?_,?_⟩
  · rw [e,probe_const,probe_const,simple_bulk,simple_bulk,Nat.add_comm j i,mul_comm (fac j:ℝ)]
  · rw [e,probe_const,probe_const]
    change c*beta j i = c*beta i j
    rw [beta_eval,beta_eval,Nat.add_comm j i,mul_comm (fac j:ℝ)]

theorem both_products (l k : List Term) : Both (eval l * eval k) := by
  have one (a : Term) : Both (unitTerm a * eval k) := by
    induction k with
    | nil => simpa [eval] using both_zero
    | cons d k ih =>
      rw [show eval (d::k)=unitTerm d+eval k by rfl, mul_add]
      apply Both.add _ ih
      let c := ((a.c:ℝ)/denom)*((d.c:ℝ)/denom)
      have eq : unitTerm a * unitTerm d = fun x y => c*(x^(a.i+d.i)*y^(a.j+d.j)) := by
        funext x y
        simp only [unitTerm,c,Pi.mul_apply,pow_add]
        ring
      rw [eq]
      exact both_mono _ _ _
  induction l with
  | nil => simpa [eval] using both_zero
  | cons a l ih =>
    rw [show eval (a::l)=unitTerm a+eval l by rfl,add_mul]
    exact (one a).add ih

theorem both (p q : P) : Both (poly p * poly q) := both_products _ _

theorem fundamental (f u v : Fn) (hf : Regular f) (hu : Regular u) (hv : Regular v)
    (h : ∀ x y, HasDerivAt (f x) ((u+v) x y) y) :
    probe bulk u + probe bulk v = probe diagonal f - probe bottom f := by
  rw [←probe_add _ hu hv]
  have hf₁ : Continuous (fun x => f x (1-x)) :=
    hf.1.comp (show Continuous (fun x : ℝ => (x,1-x)) by fun_prop)
  have hf₂ : Continuous (fun x => f x 0) :=
    hf.1.comp (show Continuous (fun x : ℝ => (x,(0:ℝ))) by fun_prop)
  have hs (x : ℝ) : (∫ y in (0:ℝ)..(1-x), (u+v) x y) = f x (1-x) - f x 0 :=
    integral_eq_sub_of_hasDerivAt (fun y _ => h x y)
      (((hu.plus hv).section_y x).intervalIntegrable _ _)
  simp only [probe,hs]
  exact integral_sub (hf₁.intervalIntegrable _ _) (hf₂.intervalIntegrable _ _)

theorem green_t (p q : P) :
    moment bulk (dt p) q + moment bulk p (dt q) =
    moment diagonal p q - moment bottom p q :=
  fundamental _ _ _ (both p q).reg (both (dt p) q).reg (both p (dt q)).reg
    fun x y => (partial_t p x y).mul (partial_t q x y)

theorem green_s (p q : P) :
    moment bulk (ds p) q + moment bulk p (ds q) =
    moment diagonal p q - moment left p q := by
  have a := both p q
  have b := both (ds p) q
  have c := both p (ds q)
  unfold moment
  rw [←b.bulk_eq,←c.bulk_eq,←a.diag_eq]
  exact fundamental _ _ _ a.rev b.rev c.rev fun x y =>
    (partial_s p y x).mul (partial_s q y x)
end
end Robin.Poly
#print axioms Robin.Poly.green_s
#print axioms Robin.Poly.green_t

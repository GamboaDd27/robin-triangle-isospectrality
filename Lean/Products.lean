import Beta
/-! From encoded sums to actual real interval integrals. -/
namespace Robin.Poly
open intervalIntegral Region
noncomputable section
set_option maxHeartbeats 5000000
abbrev Fn := ℝ → ℝ → ℝ

def Regular (f : Fn) : Prop :=
  Continuous (fun z : ℝ × ℝ => f z.1 z.2) ∧
  Continuous (fun x : ℝ => ∫ y in (0:ℝ)..(1-x), f x y)

theorem Regular.section_y {f : Fn} (h : Regular f) (x : ℝ) :
    Continuous (f x) :=
  h.1.comp (continuous_const.prodMk continuous_id)

theorem add_inner {f g : Fn} (a : Regular f) (b : Regular g) (x : ℝ) :
    (∫ y in (0:ℝ)..(1-x), (f+g) x y) =
    (∫ y in (0:ℝ)..(1-x), f x y)+(∫ y in (0:ℝ)..(1-x), g x y) :=
  integral_add ((a.section_y x).intervalIntegrable _ _) ((b.section_y x).intervalIntegrable _ _)

theorem Regular.plus {f g : Fn} (a : Regular f) (b : Regular g) : Regular (f+g) :=
  ⟨a.1.add b.1,by simp_rw [add_inner a b];exact a.2.add b.2⟩

theorem probe_add (r : Region) {f g : Fn} (a : Regular f) (b : Regular g) :
    probe r (f+g) = probe r f + probe r g := by
  have move (k : ℝ → ℝ × ℝ) (h : Continuous k) :
      (∫ t in (0:ℝ)..1, (f+g) (k t).1 (k t).2) =
        (∫ t in (0:ℝ)..1, f (k t).1 (k t).2)+(∫ t in (0:ℝ)..1, g (k t).1 (k t).2) :=
    integral_add ((a.1.comp h).intervalIntegrable _ _) ((b.1.comp h).intervalIntegrable _ _)
  cases r with
  | bulk =>
    simp only [probe,add_inner a b]
    exact integral_add (a.2.intervalIntegrable _ _) (b.2.intervalIntegrable _ _)
  | bottom => exact move (fun t => (t,0)) (by fun_prop)
  | diagonal => exact move (fun t => (t,1-t)) (by fun_prop)
  | left => exact move (fun t => (0,t)) (by fun_prop)

theorem probe_const (r : Region) (a : ℝ) (f : Fn) :
    probe r (fun x y => a*f x y) = a*probe r f := by
  cases r <;> simp only [probe,integral_const_mul]

def unitTerm (t : Term) : Fn := fun x y => ((t.c:ℝ)/denom)*x^t.i*y^t.j
def eval (l : List Term) : Fn := (l.map unitTerm).sum
def poly (p : P) := eval (terms p)
def moment (r : Region) (p q : P) := probe r (poly p * poly q)
def divisor := (common:ℝ)*(denom:ℝ)^2

structure Represents (r : Region) (f : Fn) (v : ℤ) : Prop where
  reg : Regular f
  amount : probe r f = (v:ℝ) / divisor

theorem Represents.plus {r : Region} {f g : Fn} {x y : ℤ} (p : Represents r f x)
    (q : Represents r g y) : Represents r (f+g) (x+y) := by
  refine ⟨p.reg.plus q.reg,?_⟩
  rw [probe_add _ p.reg q.reg,p.amount,q.amount,Int.cast_add,add_div]

theorem Represents.zero (r : Region) : Represents r 0 0 := by
  constructor
  · constructor <;> simp <;> exact continuous_const
  · cases r <;> simp [probe]

theorem product_one (r : Region) (a d : Term) (ha : a.i+a.j ≤ 44) (hd : d.i+d.j ≤ 44) :
    Represents r (unitTerm a * unitTerm d) (a.c*(d.c*(weight r (idx a+idx d):ℤ))) := by
  let c := ((a.c:ℝ)/denom)*((d.c:ℝ)/denom)
  have e : unitTerm a * unitTerm d = fun x y => c*(x^(a.i+d.i)*y^(a.j+d.j)) := by
    funext x y
    simp only [unitTerm,c,Pi.mul_apply,pow_add]
    ring
  rw [e]
  constructor
  · constructor
    · fun_prop
    · simp only [integral_const_mul,ipower]
      fun_prop
  · rw [probe_const,monomial r _ _ (by omega),show idx a+idx d=a.i+d.i+89*(a.j+d.j) by
      unfold idx; omega]
    unfold c divisor
    push_cast
    ring

theorem product_all (r : Region) (l k : List Term)
    (hl : ∀ a ∈ l, a.i+a.j ≤ 44) (hk : ∀ a ∈ k, a.i+a.j ≤ 44) :
    Represents r (eval l * eval k) (pairZ r l k) := by
  have aux (a : Term) (ha : a.i+a.j ≤ 44) :
      Represents r (unitTerm a * eval k)
        (total k (fun d => a.c*(d.c*(weight r (idx a+idx d):ℤ)))) := by
    clear hl
    induction k with
    | nil => simpa [eval,total] using Represents.zero r
    | cons d k ih =>
      rw [show eval (d::k)=unitTerm d+eval k by rfl, mul_add]
      exact (product_one r a d ha (hk _ (by simp))).plus (ih (fun t ht => hk _ (by simp [ht])))
  induction l with
  | nil => simpa [eval,pairZ,total] using Represents.zero r
  | cons a l ih =>
    rw [show eval (a::l)=unitTerm a+eval l by rfl,add_mul]
    exact (aux a (hl _ (by simp))).plus (ih (fun t ht => hl _ (by simp [ht])))

theorem certified {p q : P} {r : Region} {z : ℤ}
    (hp : ok p = true) (hq : ok q = true) (e : fast r p q = z) :
    moment r p q = (z:ℝ)/divisor := by
  rw [←e,sound hp hq]
  exact (product_all r _ _ (adm hp) (adm hq)).amount

end
end Robin.Poly
#print axioms Robin.Poly.certified

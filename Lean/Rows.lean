import Convolution
import Weights
namespace Robin.Poly
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

def rowTerms (i j : ℕ) : List ℤ → List Term
| [] => []
| c::r => ⟨i,j,c⟩ :: rowTerms (i+1) j r

def termsAt (j : ℕ) : P → List Term
| [] => []
| v::p => rowTerms 0 j v ++ termsAt (j+1) p
def terms := termsAt 0

theorem packed_row (b : ℤ) (j : ℕ) (v : List ℤ) (i : ℕ) :
    packed b (rowTerms i j v) = b^(i+89*j)*row b v := by
  induction v generalizing i with
  | nil => simp [rowTerms,packed,total,row]
  | cons c r ih =>
    change c*b^(i+89*j)+packed b (rowTerms (i+1) j r) = _ * (c+b*row b r)
    rw [ih,show i+1+89*j=(i+89*j)+1 by omega,pow_succ]
    ring

theorem packed_at (b : ℤ) (p : P) (j : ℕ) :
    packed b (termsAt j p) = b^(89*j)*pack b p := by
  induction p generalizing j with
  | nil => simp [termsAt,packed,total,pack]
  | cons v p ih =>
    have pa (l k : List Term) : packed b (l++k) = packed b l+packed b k := by simp only [packed,total,List.map_append,List.sum_append]
    rw [termsAt,pa]
    rw [packed_row,ih,pack,Nat.zero_add,Nat.mul_succ,pow_add]
    ring

theorem mass_row (j : ℕ) (v : List ℤ) (i : ℕ) :
    l1 (rowTerms i j v) = row 1 (v.map (fun z => (z.natAbs : ℤ))) := by
  induction v generalizing i with
  | nil => rfl
  | cons c r ih =>
    change |c| + l1 (rowTerms (i+1) j r) = (c.natAbs : ℤ)+1*_
    rw [ih,one_mul,Int.natCast_natAbs]

theorem mass_at (p : P) (j : ℕ) : l1 (termsAt j p) = size p := by
  induction p generalizing j with
  | nil => rfl
  | cons v p ih =>
    rw [termsAt]
    have eq (a b : List Term) : l1 (a++b) = l1 a+l1 b := by
      simp only [l1,total,List.map_append,List.sum_append]
    rw [eq,ih,mass_row]
    simp [size,pack]

def admissible (p : P) : Prop := ∀ t ∈ terms p, t.i+t.j ≤ 44

theorem row_degree (i j : ℕ) (v : List ℤ) (a : Term) (h : a ∈ rowTerms i j v) :
    a.j=j ∧ a.i < i+v.length := by
  induction v generalizing i with
  | nil => simp [rowTerms] at h
  | cons c r ih =>
    simp only [rowTerms,List.mem_cons] at h
    rcases h with h|h
    · subst a; simp
    · have hh := ih _ h
      simp only [List.length_cons]
      exact ⟨hh.1,by omega⟩

theorem at_degree (n j : ℕ) (p : P) (h : shape n p = true) (a : Term)
    (g : a ∈ termsAt j p) : a.i+a.j < n+j := by
  induction p generalizing n j with
  | nil => simp [termsAt] at g
  | cons v p ih =>
    cases n with
    | zero => simp [shape] at h
    | succ n =>
      simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at h
      simp only [termsAt,List.mem_append] at g
      rcases g with g|g
      · obtain ⟨e,f⟩ := row_degree _ _ _ _ g
        omega
      · have hh := ih n (j+1) h.2 g
        omega

theorem adm {p : P} (h : ok p = true) : admissible p := by
  intro a ha
  have t := at_degree 45 0 p (Bool.and_eq_true_iff.mp h).1 a ha
  omega

theorem idx_le {p : P} (h : ok p = true) (a : Term) (ha : a ∈ terms p) : idx a ≤ 3960 := by
  unfold idx
  have g := adm h a ha
  omega

theorem size_le {p : P} (h : ok p = true) :
    0 ≤ l1 (terms p) ∧ l1 (terms p) ≤ (2:ℤ)^239 := by
  refine ⟨?_,by rw [terms,mass_at]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
  unfold l1 total
  apply List.sum_nonneg
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  exact abs_nonneg _

theorem kernel_size (r : Region) : block 1 (weight r) 13 0 ≤ 2^490 := by
  cases r <;> decide +kernel

theorem sound {p q : P} (hp : ok p = true) (hq : ok q = true) (r : Region) :
    fast r p q = pairZ r (terms p) (terms q) := by
  rw [fast_eq]
  have h := convolution base (by decide +kernel) r (terms p) (terms q) (idx_le hp) (idx_le hq)
  have h1 (v : P) : packed (base:ℤ) (terms v) = pack base v := by
    rw [terms,packed_at]; simp
  rw [h1,h1] at h
  have small : l1 (terms p)*l1 (terms q)*(block 1 (weight r) 13 0:ℤ) < ((base/2:ℕ):ℤ) := by
    obtain ⟨pa,pb⟩ := size_le hp
    obtain ⟨qa,qb⟩ := size_le hq
    have u : (block 1 (weight r) 13 0:ℤ) ≤ (2:ℤ)^490 := by exact_mod_cast kernel_size r
    exact lt_of_le_of_lt (mul_le_mul (mul_le_mul pb qb qa (by positivity)) u (by positivity)
      (by positivity)) (by decide +kernel)
  exact h.readout (by decide +kernel) (by decide +kernel) small
end Robin.Poly
#print axioms Robin.Poly.sound

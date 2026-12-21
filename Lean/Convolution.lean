import Digits
/-! The integer computed by the kernel is a weighted bilinear form.
At the central digit the two exponent codes add to the weight index. -/
namespace Robin.Poly
open Finset
set_option maxHeartbeats 5000000

theorem block_eq (b : ℕ) (f : ℕ → ℕ) (m i : ℕ) :
    block b f m i = ∑ j ∈ range (2^m), f (i+j)*b^(2^m-1-j) := by
  induction m generalizing i with
  | zero => simp [block]
  | succ m ih =>
    have hn : 0 < 2^m := by positivity
    rw [block,ih,ih,pow_succ,mul_two,sum_range_add,sum_mul]
    congr 1
    · refine sum_congr rfl ?_
      intro j hj
      rw [mem_range] at hj
      rw [mul_assoc,←pow_add,show 2^m-1-j+2^m = 2^m+2^m-1-j by omega]
    · refine sum_congr rfl ?_
      intro j hj
      rw [add_assoc i,show 2^m+2^m-1-(2^m+j)=2^m-1-j by omega]

theorem atom (b : ℕ) (hb : 1 ≤ b) (f : ℕ → ℕ) (m n e : ℕ)
    (h : 2^m=n+2) (he : e ≤ n+1) :
    Digit n (b:ℤ) ((b:ℤ)^e * block b f m 0) (f e) (block 1 f m 0) := by
  have hb' : (1:ℤ) ≤ b := by exact_mod_cast hb
  have l := Digit.total (n:=n) (b:=(b:ℤ)) (range (2^m))
      (fun j => (b:ℤ)^e * (f j * (b:ℤ)^(2^m-1-j)))
      (fun j => if j = e then (f j:ℤ) else 0) (fun j => (f j:ℤ)) (by
    intro j hj
    rw [mem_range] at hj
    have hx := (Digit.unit_power (n:=n) (j:=e+(2^m-1-j)) hb').scale (f j)
    have cond : e+(2^m-1-j)=n+1 ↔ j=e := by omega
    rw [if_congr cond rfl rfl,abs_of_nonneg (Int.natCast_nonneg _),mul_one,pow_add] at hx
    rw [mul_left_comm]
    simpa only [mul_ite,mul_one,mul_zero] using hx)
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr (show e<2^m by omega))] at l
  simp only [block_eq,zero_add,one_pow,mul_one,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,mul_sum]
  exact l

structure Term where
  i : ℕ
  j : ℕ
  c : ℤ
def idx (t : Term) : ℕ := t.i+89*t.j
def total (l : List Term) (f : Term → ℤ) := (l.map f).sum
def packed (b : ℤ) (l : List Term) := total l fun t => t.c*b^(idx t)
def l1 (l : List Term) := total l fun t => |t.c|
def pairZ (r : Region) (l k : List Term) := total l fun a =>
  total k fun d => a.c*(d.c*(weight r (idx a+idx d):ℤ))

theorem total_mul (l : List Term) (f : Term → ℤ) (x : ℤ) :
    total l (fun a => f a*x) = total l f * x := List.sum_map_mul_right _ _ _
theorem mul_total (l : List Term) (f : Term → ℤ) (x : ℤ) :
    total l (fun a => x*f a) = x * total l f := List.sum_map_mul_left _ _ _

theorem convolution (b : ℕ) (hb : 1 ≤ b) (r : Region) (l k : List Term)
    (hl : ∀ a ∈ l, idx a ≤ 3960) (hk : ∀ a ∈ k, idx a ≤ 3960) :
    Digit 8190 (b:ℤ) (packed b l * packed b k * block b (weight r) 13 0)
      (pairZ r l k) (l1 l * l1 k * block 1 (weight r) 13 0) := by
  let B : ℤ := b
  let W : ℤ := block b (weight r) 13 0
  let F : ℤ := block 1 (weight r) 13 0
  have aux (a : Term) (ha : a ∈ l) :
      Digit 8190 B (a.c*B^(idx a) * (packed B k * W))
        (total k fun t => a.c*(t.c*(weight r (idx a+idx t):ℤ))) (|a.c| *(l1 k*F)) := by
    have hd := Digit.aggregate (n:=8190) (b:=B) k
      (fun t => a.c*B^(idx a) * (t.c*B^(idx t)*W))
      (fun t => a.c*(t.c*(weight r (idx a+idx t):ℤ))) (fun t => |a.c| * (|t.c| *F)) (by
      intro t ht
      have h0 := ((atom b hb (weight r) 13 8190 (idx a+idx t) (by decide)
        (by have := hl a ha; have := hk t ht; omega)).scale t.c).scale a.c
      rw [pow_add] at h0
      rw [show a.c*B^(idx a)*(t.c*B^(idx t)*W) = a.c*(t.c*(B^(idx a)*B^(idx t)*W)) by ring]
      exact h0)
    rw [List.sum_map_mul_left,List.sum_map_mul_right,List.sum_map_mul_left k _ |a.c|,
        List.sum_map_mul_right] at hd
    exact hd
  unfold packed l1 pairZ
  rw [mul_assoc,mul_assoc (total l _),←total_mul l,←total_mul l]
  exact Digit.aggregate _ _ _ _ aux
end Robin.Poly

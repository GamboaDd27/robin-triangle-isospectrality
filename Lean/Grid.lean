import LocalPair

/-!
A three-dimensional cubical coloring lemma. We weight the circulation of
b dc around a face by the first color a at its lower vertex. Its discrete
divergence vanishes wherever at least one color is constant. If the three
colors take 0 and 1 on the corresponding opposite faces, the total
divergence is 1. The calculation needs neither a triangulation nor degree.
-/
namespace Robin.Grid
open Finset
set_option maxHeartbeats 4500000
abbrev Field := ℕ → ℕ → ℕ → V
def edge (p q : V) := p 1 * (q 2 - p 2)
def face (p q s t : V) := p 0 * (edge p q + edge q t - edge s t - edge p s)
def X (f : Field) (i j k : ℕ) :=
  face (f i j k) (f i (j+1) k) (f i j (k+1)) (f i (j+1) (k+1))
def Y (f : Field) (i j k : ℕ) :=
  face (f i j k) (f (i+1) j k) (f i j (k+1)) (f (i+1) j (k+1))
def Z (f : Field) (i j k : ℕ) :=
  face (f i j k) (f (i+1) j k) (f i (j+1) k) (f (i+1) (j+1) k)
def Flat (f : Field) (i j k : ℕ) : Prop :=
  ∃ a : Fin 3, ∀ x y z : ℕ, i ≤ x → x ≤ i+1 → j ≤ y → y ≤ j+1 → k ≤ z → z ≤ k+1 →
    f x y z a = f i j k a

theorem zero {f : Field} {i j k : ℕ} (h : Flat f i j k) :
    X f (i+1) j k - X f i j k =
    (Y f i (j+1) k - Y f i j k) - (Z f i j (k+1) - Z f i j k) := by
  obtain ⟨a,h⟩ := h
  have hx := h (i+1) j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy := h i (j+1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hz := h i j (k+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hxy := h (i+1) (j+1) k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hyz := h i (j+1) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hxz := h (i+1) j (k+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hall := h (i+1) (j+1) (k+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl
  · simp only [X,Y,Z,face,hx,hy,hz]; ring
  · simp only [X,Y,Z,face,edge,hx,hy,hz,hxy,hxz,hyz]; ring
  · simp only [X,Y,Z,face,edge,hx,hy,hz,hxy,hxz,hyz,hall]; ring

structure Walls (n : ℕ) (f : Field) : Prop where
  x0 : ∀ j k, f 0 j k 0 = 0
  x1 : ∀ j k, f n j k 0 = 1
  y0 : ∀ i k, f i 0 k 1 = 0
  y1 : ∀ i k, f i n k 1 = 1
  z0 : ∀ i j, f i j 0 2 = 0
  z1 : ∀ i j, f i j n 2 = 1

theorem totalX {n : ℕ} {f : Field} (w : Walls n f) :
    ∑ j ∈ range n, ∑ k ∈ range n, (X f n j k - X f 0 j k) = 1 := by
  let E (j k : ℕ) := edge (f n j k) (f n (j+1) k)
  let D (j k : ℕ) := edge (f n j k) (f n j (k+1))
  have eq (j k : ℕ) : X f n j k - X f 0 j k =
      (D (j+1) k - D j k) - (E j (k+1) - E j k) := by
    simp only [X,face,w.x1,w.x0,E,D]
    ring
  have row (j : ℕ) : ∑ k ∈ range n, (X f n j k-X f 0 j k) =
      ∑ k ∈ range n, (D (j+1) k-D j k) := by
    simp_rw [eq]
    rw [sum_sub_distrib, sum_range_sub (E j)]
    simp [E,edge,w.z0,w.z1]
  simp_rw [row]
  rw [sum_comm]
  have h (k : ℕ) : ∑ j ∈ range n, (D (j+1) k-D j k) =
      f n n (k+1) 2 - f n n k 2 := by
    rw [sum_range_sub (fun j => D j k)]
    simp [D,edge,w.y0,w.y1]
  simp_rw [h]
  rw [sum_range_sub (fun k => f n n k 2), w.z1, w.z0, sub_zero]

theorem nonflat {n : ℕ} {f : Field} (w : Walls n f) :
    ∃ i < n, ∃ j < n, ∃ k < n, ¬ Flat f i j k := by
  by_contra! h
  have faceY (i k : ℕ) : ∑ j ∈ range n, (Y f i (j+1) k-Y f i j k) = 0 := by
    rw [sum_range_sub (fun j => Y f i j k)]
    simp only [Y, face, edge,w.y0,w.y1]
    ring
  have faceZ (i j : ℕ) : ∑ k ∈ range n, (Z f i j (k+1)-Z f i j k) = 0 := by
    rw [sum_range_sub (Z f i j)]
    simp [Z,face,edge,w.z0,w.z1]
  have slab (i : ℕ) (hi : i ∈ range n) :
      ∑ j ∈ range n, ∑ k ∈ range n, (X f (i+1) j k-X f i j k) = 0 := by
    calc
      _ = ∑ j ∈ range n, ∑ k ∈ range n,
           ((Y f i (j+1) k-Y f i j k)-(Z f i j (k+1)-Z f i j k)) := by
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro k hk
        exact zero (h i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk))
      _ = 0 := by
        have hh (j : ℕ) : ∑ k ∈ range n, ((Y f i (j+1) k-Y f i j k)-
            (Z f i j (k+1)-Z f i j k)) = ∑ k ∈ range n, (Y f i (j+1) k-Y f i j k) := by
          rw [sum_sub_distrib,faceZ,sub_zero]
        simp_rw [hh]
        rw [sum_comm]
        simp [faceY]
  let flux (i : ℕ) := ∑ j ∈ range n, ∑ k ∈ range n, X f i j k
  have hs : ∑ i ∈ range n, (flux (i+1)-flux i) = 0 := by
    apply sum_eq_zero
    intro i hi
    simpa only [flux,sum_sub_distrib] using slab i hi
  rw [sum_range_sub] at hs
  have ht : flux n - flux 0 = 1 := by simpa only [flux,sum_sub_distrib] using totalX w
  exact zero_ne_one (hs.symm.trans ht)
end Robin.Grid

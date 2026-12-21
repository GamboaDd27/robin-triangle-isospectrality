import CubeFixed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
A mesh-free fifth-mode bound. The geometric input consists of three
one-dimensional integral inequalities on each of four horizontal bands.
The finite-dimensional rank argument, the strip constants and absorption
of the cross term are proved here. No inertia computation enters this route.
-/
namespace Robin.LocalPair
open Finset
set_option maxHeartbeats 3000000
noncomputable section

structure Band where
  a : ℝ
  h : ℝ
  γ : ℝ
  c : ℝ

def bands (j : Fin 4) : Band :=
  if j = 0 then ⟨0.218,0.239,0.04,4⟩ else
  if j = 1 then ⟨0.167,0.248,0.13,9⟩ else
  if j = 2 then ⟨0.113,0.254,0.20,15⟩ else ⟨0.058,0.267,0.25,32⟩

def left (j : Fin 4) : ℝ :=
  if j = 0 then 0 else if j = 1 then 0.237 else if j = 2 then 0.483 else 0.735
def right (j : Fin 4) : ℝ :=
  if j = 0 then 0.237 else if j = 1 then 0.483 else if j = 2 then 0.735 else 1

def Band.b (s : Band) := (161-s.c)*s.h^2*(20/197)
def Band.d (s : Band) := 1-s.γ-161*s.a^2*(20/197)
def Band.trace (s : Band) := s.a/2+s.a^2/(12*s.γ)

structure Good (s : Band) : Prop where
  gamma : 0 < s.γ
  c0 : 0 ≤ s.c
  c1 : s.c < 161
  ct : s.c*s.trace ≤ 1
  small : s.b < 1
  margin : 0 < (1-s.b)*s.d - 0.127^2*s.b

theorem band_check (j : Fin 4) : Good (bands j) ∧
    0.218*(1-left j) ≤ (bands j).a ∧ 1.007*(right j-left j) ≤ (bands j).h := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> refine ⟨?_,?_,?_⟩
  all_goals try apply Good.mk
  all_goals norm_num [Band.b,Band.d,Band.trace,bands,left,right]

theorem geom_bounds {x : V} (hx : x ∈ Cube) (P : V) (h : P = A x ∨ P = B x) :
    P 0 ≤ 0.218 ∧ P 1 ≤ 1.007 ∧
    (P 2)^2-P 0*P 2+(P 0)^2/3 ≤ 0.127^2*(P 1)^2 := by
  obtain ⟨a,b⟩ := bounds hx 0
  obtain ⟨c,d⟩ := bounds hx 1
  obtain ⟨f,g⟩ := bounds hx 2
  unfold r at a b c d f g
  rcases h with rfl | rfl
  · norm_num [A,triple]
    constructor
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]
  · norm_num [B,triple]
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr c),sq_nonneg (x 2)]

structure Parts (s : Band) where
  X : ℝ
  Y : ℝ
  mean : ℝ
  osc : ℝ
  edge : ℝ
  edge0 : 0 ≤ edge
  horizontal : osc ≤ s.a^2*(20/197)*X^2
  vertical : mean ≤ s.h^2*(20/197)*(Y+0.127*X)^2
  endpoints : mean ≤ s.trace*(edge+s.γ*X^2)

theorem band_sq {s : Band} (h : Good s) (x y : ℝ) :
    s.b*(y+0.127*x)^2 ≤ s.d*x^2+y^2 := by
  have u := mul_nonneg h.margin.le (sq_nonneg x)
  have v := sq_nonneg ((1-s.b)*y-s.b*0.127*x)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.small)
  linarith only [u,v]

theorem one_band {s : Band} (h : Good s) (p : Parts s) :
    161*(p.osc+p.mean) ≤ p.X^2+p.Y^2+p.edge := by
  have he := mul_le_mul_of_nonneg_left p.endpoints h.c0
  rw [← mul_assoc] at he
  have hu := he.trans (mul_le_of_le_one_left
    (add_nonneg p.edge0 (mul_nonneg h.gamma.le (sq_nonneg p.X))) h.ct)
  have hv := mul_le_mul_of_nonneg_left p.vertical (sub_pos.mpr h.c1).le
  have ht := band_sq h p.X p.Y
  unfold Band.b Band.d at ht
  linarith only [p.horizontal,hu,hv,ht]

structure Slices (μ : ℕ → ℝ) where
  integrals : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)
  restrict : ∀ u, integrals u = 0 →
    161*(∑ j : Fin 5, (u j)^2) ≤ ∑ j : Fin 5, μ j.val*(u j)^2

theorem fifth {μ : ℕ → ℝ} (h : Monotone μ) (s : Slices μ) : 161 ≤ μ 4 := by
  have hn : s.integrals.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simp)
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have q := s.restrict u (LinearMap.mem_ker.mp hu)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have pos : 0 < ∑ i : Fin 5, (u i)^2 := sum_pos' (fun i _ => sq_nonneg _)
    ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  apply le_of_mul_le_mul_right _ pos
  apply q.trans
  rw [mul_sum]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (h (show i.val ≤ 4 by omega)) (sq_nonneg _))
  
end
end Robin.LocalPair
#print axioms Robin.LocalPair.one_band
#print axioms Robin.LocalPair.fifth

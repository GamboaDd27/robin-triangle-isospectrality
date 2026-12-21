import Grid
import Quadratic

/-! A proof of the fixed point principle needed for the localized result.
The grid argument works directly on the closed sup-norm cube. -/
namespace Robin.LocalPair
open Set
set_option maxHeartbeats 3500000
noncomputable section

theorem rpos : 0 < r := by norm_num [r]
theorem compCube : IsCompact Cube := by
  have : Cube = Metric.closedBall (0:V) r := by
    ext x
    simp [Cube,Metric.mem_closedBall]
  rw [this]
  exact isCompact_closedBall (0:V) r

def axis (n i : ℕ) : ℝ := -r+(2*r/n)*i
def node (n i j k : ℕ) : V := triple (axis n i) (axis n j) (axis n k)

theorem axis_end {n : ℕ} (hn : 0 < n) : axis n n = r := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  unfold axis
  rw [div_mul_cancel₀ _ np.ne']
  ring

theorem axis_ok {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : |axis n i| ≤ r := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have e := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ n by exact_mod_cast hi)
    (show (0:ℝ) ≤ 2*r/n from (div_pos (mul_pos (by norm_num) rpos) np).le)
  rw [div_mul_cancel₀ _ np.ne'] at e
  have t := rpos
  rw [axis,abs_le]
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem node_ok {n i j k : ℕ} (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n)
    (hk : k ≤ n) : node n i j k ∈ Cube := by
  apply (pi_norm_le_iff_of_nonneg rpos.le).mpr
  intro a
  rw [Real.norm_eq_abs]
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact axis_ok hn hi
  · exact axis_ok hn hj
  · exact axis_ok hn hk

def tag (x w : ℝ) : ℝ := if x=r then 1 else if x=-r then 0 else if w<0 then 1 else 0

def label (f : V → V) (x : V) : V := fun a => tag (x a) ((f x-x) a)
def color (f : V → V) (n : ℕ) : Grid.Field := fun i j k => label f (node n i j k)

theorem walls (f : V → V) {n : ℕ} (hn : 0<n) : Grid.Walls n (color f n) := by
  have l : axis n 0 = -r := by simp [axis]
  have h : -r ≠ r := by linarith [rpos]
  constructor <;> intro i j <;> simp [color,label,node,triple,l,axis_end hn,tag,h]

theorem bounds {x : V} (h : x ∈ Cube) (a : Fin 3) : -r ≤ x a ∧ x a ≤ r := by
  have v := (norm_le_pi_norm x a).trans (show ‖x‖ ≤ r from h)
  rw [Real.norm_eq_abs] at v
  exact abs_le.mp v

theorem label_pos {f : V → V} {x : V} {a : Fin 3} (h : f x ∈ Cube)
    (hp : 0 < (f x-x) a) : label f x a = 0 := by
  have he : x a ≠ r := by
    rw [Pi.sub_apply] at hp
    linarith [(bounds h a).2]
  rw [Pi.sub_apply] at hp
  simp [label,tag,he]; intro; linarith

theorem label_neg {f : V → V} {x : V} {a : Fin 3} (h : f x ∈ Cube)
    (hp : (f x-x) a < 0) : label f x a = 1 := by
  have he : x a ≠ -r := by
    rw [Pi.sub_apply] at hp
    linarith [(bounds h a).1]
  rw [Pi.sub_apply] at hp
  simp [label,tag,he]; intro; linarith

theorem spacing {n : ℕ} {δ : ℝ} (hd : 0 < δ) (hn : (2*r)/δ < n)
    {i j : ℕ} (hl : i ≤ j) (hu : j ≤ i+1) : |axis n j - axis n i| < δ := by
  have hr := rpos
  have pn : (0:ℝ) < n := lt_trans (by positivity) hn
  have h := (div_lt_iff₀ hd).mp hn
  have he : 2*r/n < δ := (div_lt_iff₀ pn).mpr (by linarith)
  have : j=i ∨ j=i+1 := by omega
  rcases this with rfl|rfl
  · simpa using hd
  · rw [show axis n (i+1)-axis n i = 2*r/n by simp [axis]; ring,abs_of_pos (by positivity)]
    exact he

theorem fixed_cube : Fixed := by
  intro f hf hm
  let g := f - id
  have hc : ContinuousOn g Cube := hf.sub continuous_id.continuousOn
  have ne : Cube.Nonempty := ⟨0,by show ‖(0:V)‖ ≤ r; simpa using rpos.le⟩
  obtain ⟨p,hp,hmin⟩ := compCube.exists_isMinOn ne hc.norm
  by_cases eq : f p = p
  · exact ⟨p,hp,eq⟩
  have he : 0 < ‖g p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  obtain ⟨δ,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (compCube.uniformContinuousOn_of_continuous hc) _ he
  obtain ⟨n,hn⟩ := exists_nat_gt (2*r/δ)
  have hr := rpos
  have np : 0<n := by exact_mod_cast (show (0:ℝ) < n from lt_trans (by positivity) hn)
  obtain ⟨i,hi,j,hj,k,hk,nonflat⟩ := Grid.nonflat (walls f np)
  let x := node n i j k
  have hx : x ∈ Cube := node_ok np hi.le hj.le hk.le
  have big : ¬ ∀ a, ‖g x a‖ < ‖g p‖ :=
    fun h => (not_lt_of_ge (hmin hx)) ((pi_norm_lt_iff he).mpr h)
  obtain ⟨a,ha⟩ := not_forall.mp big
  rw [Real.norm_eq_abs,not_lt] at ha
  exfalso
  apply nonflat
  refine ⟨a,?_⟩
  intro i' j' k' i0 i1 j0 j1 k0 k1
  let y := node n i' j' k'
  have hy : y ∈ Cube := node_ok np (by omega) (by omega) (by omega)
  have dist : dist y x < δ := by
    rw [dist_eq_norm]
    apply (pi_norm_lt_iff hd).mpr
    intro b
    rw [Real.norm_eq_abs,Pi.sub_apply]
    have : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact spacing hd hn i0 i1
    · exact spacing hd hn j0 j1
    · exact spacing hd hn k0 k1
  have hv := hclose y hy x hx dist
  rw [dist_eq_norm] at hv
  have hh := lt_of_le_of_lt (norm_le_pi_norm (g y-g x) a) hv
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_lt] at hh
  change label f y a = label f x a
  rcases le_total 0 (g x a) with h|h
  · rw [abs_of_nonneg h] at ha
    exact (label_pos (hm hy) (show 0 < g y a by linarith)).trans
      (label_pos (hm hx) (show 0 < g x a by linarith)).symm
  · rw [abs_of_nonpos h] at ha
    exact (label_neg (hm hy) (show g y a < 0 by linarith)).trans
      (label_neg (hm hx) (show g x a < 0 by linarith)).symm

end
end Robin.LocalPair
#print axioms Robin.LocalPair.fixed_cube

import Robustness
/-!
Finite arithmetic after exact integration. A record contains rational bulk
and edge moments. No irrational edge length is replaced by a decimal equality.
-/
namespace Robin.LocalPair.Numeric
noncomputable section
set_option maxHeartbeats 5000000

structure Factor where
  l : ℝ
  inv : ℝ

def len (q : ℝ) : Factor := ⟨Real.sqrt q, (Real.sqrt q)⁻¹⟩
def fits (a b : Factor) (q : ℝ) : Prop := 0 < a.l ∧ a.l^2 ≤ q ∧
  q ≤ b.l^2 ∧ 0 ≤ b.l ∧ 0 ≤ a.inv ∧ 0 ≤ b.inv ∧ a.inv*b.l ≤ 1 ∧ 1 ≤ b.inv*a.l

def inside (x y : Factor) : Prop := x.l ≤ y.l ∧ x.inv ≤ y.inv

theorem factor_bound {a b : Factor} {q : ℝ} (h : fits a b q) :
    inside a (len q) ∧ inside (len q) b := by
  obtain ⟨p,r,s,t,u,v,i,j⟩ := h
  have z := Real.sq_sqrt ((sq_nonneg _).trans r)
  have lo : a.l ≤ Real.sqrt q := by nlinarith [Real.sqrt_nonneg q]
  have hi : Real.sqrt q ≤ b.l := by nlinarith [Real.sqrt_nonneg q]
  have pos := p.trans_le lo
  refine ⟨⟨lo,?_⟩,⟨hi,?_⟩⟩
  · change a.inv ≤ (Real.sqrt q)⁻¹
    rw [← one_div,le_div_iff₀ pos]
    exact (mul_le_mul_of_nonneg_left hi u).trans i
  · change (Real.sqrt q)⁻¹ ≤ b.inv
    rw [← one_div,div_le_iff₀ pos]
    exact j.trans (mul_le_mul_of_nonneg_left lo v)

structure Lengths where
  bottom : Factor
  diagonal : Factor
  left : Factor

def lengths (s : Bool) : Lengths :=
  let p := path s 0
  ⟨len ((p 0)^2),len ((p 0-p 2)^2+(p 1)^2),len ((p 2)^2+(p 1)^2)⟩

def covers (a b : Lengths) (s : Bool) : Prop :=
  let p := path s 0
  fits a.bottom b.bottom ((p 0)^2) ∧ fits a.diagonal b.diagonal ((p 0-p 2)^2+(p 1)^2) ∧
    fits a.left b.left ((p 2)^2+(p 1)^2)

def below (x y : Lengths) : Prop :=
  inside x.bottom y.bottom ∧ inside x.diagonal y.diagonal ∧ inside x.left y.left

theorem bracket {a b : Lengths} {s : Bool} (h : covers a b s) :
    below a (lengths s) ∧ below (lengths s) b := by
  obtain ⟨x,y,z⟩ := h
  obtain ⟨i,j⟩ := factor_bound x
  obtain ⟨k,l⟩ := factor_bound y
  obtain ⟨m,n⟩ := factor_bound z
  exact ⟨⟨i,k,m⟩,j,l,n⟩

-- u and v store the NEGATIVES of the derivatives, before division by mass.
structure Four where
  q : ℝ
  err : ℝ
  u : ℝ
  v : ℝ

def Four.ordered (x y : Four) : Prop :=
  x.q ≤ y.q ∧ x.err ≤ y.err ∧ x.u ≤ y.u ∧ x.v ≤ y.v
def Four.add (x y : Four) : Four := ⟨x.q+y.q,x.err+y.err,x.u+y.u,x.v+y.v⟩

theorem Four.add_le {x y p q : Four} (h : x.ordered y) (g : p.ordered q) :
    (x.add p).ordered (y.add q) := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨e,f,i,j⟩ := g
  exact ⟨add_le_add a e,add_le_add b f,add_le_add c i,add_le_add d j⟩

structure Edge where
  p : ℝ
  n : ℝ
  u : ℝ
  v : ℝ

def Edge.pos (e : Edge) : Prop := 0 ≤ e.p ∧ 0 ≤ e.n ∧ 0 ≤ e.u ∧ 0 ≤ e.v
def Edge.val (e : Edge) (x : Factor) : Four :=
  ⟨e.p*x.l,e.p*x.l+e.n*x.inv,e.u*x.inv,e.v*x.inv⟩

theorem Edge.mono {e : Edge} {x y : Factor} (h : e.pos) (g : inside x y) :
    (e.val x).ordered (e.val y) := by
  obtain ⟨a,b,c,d⟩ := h
  have m := mul_le_mul_of_nonneg_left g.1 a
  exact ⟨m,add_le_add m (mul_le_mul_of_nonneg_left g.2 b),
    mul_le_mul_of_nonneg_left g.2 c,mul_le_mul_of_nonneg_left g.2 d⟩

structure Record where
  m : ℝ
  bulk : Four
  bottom : Edge
  diagonal : Edge
  left : Edge

def Record.pos (d : Record) : Prop :=
  d.bottom.pos ∧ d.diagonal.pos ∧ d.left.pos
def Record.val (d : Record) (x : Lengths) : Four :=
  ((d.bulk.add (d.bottom.val x.bottom)).add (d.diagonal.val x.diagonal)).add (d.left.val x.left)

theorem Record.mono {d : Record} {x y : Lengths} (h : d.pos) (g : below x y) :
    (d.val x).ordered (d.val y) := by
  have b : d.bulk.ordered d.bulk := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  exact Four.add_le (Four.add_le (Four.add_le b (Edge.mono h.1 g.1)) (Edge.mono h.2.1 g.2.1))
    (Edge.mono h.2.2 g.2.2)

def Checks (d : Record) (a b : Lengths) (s : Bool) (i : Fin 4) (u v : ℝ) : Prop :=
  d.pos ∧ 0.999 ≤ d.m ∧ d.m ≤ 1.001 ∧
  (d.val b).err ≤ eta i^2 ∧
  (center s i - 0.000000000001)*d.m ≤ (d.val a).q ∧
  (d.val b).q ≤ (center s i + 0.000000000001)*d.m ∧
  (u-0.000001)*d.m ≤ (d.val a).u ∧ (d.val b).u ≤ (u+0.000001)*d.m ∧
  (v-0.000001)*d.m ≤ (d.val a).v ∧ (d.val b).v ≤ (v+0.000001)*d.m

structure Valid (d : Record) (s : Bool) (i : Fin 4) (u v : ℝ) : Prop where
  size : 0.999 ≤ d.m
  high : d.m ≤ 1.001
  flux : (d.val (lengths s)).err ≤ eta i^2
  base : |(d.val (lengths s)).q/d.m - center s i| ≤ 0.000000000001
  du : |(d.val (lengths s)).u/d.m - u| ≤ 0.000001
  dv : |(d.val (lengths s)).v/d.m - v| ≤ 0.000001

theorem validate {d : Record} {a b : Lengths} {s : Bool} {i : Fin 4} {u v : ℝ}
    (h : covers a b s) (p : Checks d a b s i u v) : Valid d s i u v := by
  obtain ⟨hp,hm,mx,fl,lq,hq,lu,hu,lv,hv⟩ := p
  obtain ⟨l,f⟩ := bracket h
  obtain ⟨l1,_,l2,l3⟩ := Record.mono hp l
  obtain ⟨h1,h0,h2,h3⟩ := Record.mono hp f
  have pos : 0 < d.m := by linarith
  have k (x y e : ℝ) (lo : (y-e)*d.m ≤ x) (hi : x ≤ (y+e)*d.m) : |x/d.m-y| ≤ e := by
    rw [abs_le]
    constructor <;> linarith [(le_div_iff₀ pos).mpr lo,(div_le_iff₀ pos).mpr hi]
  exact ⟨hm,mx,h0.trans fl,k _ _ _ (lq.trans l1) (h1.trans hq),
    k _ _ _ (lu.trans l2) (h2.trans hu),k _ _ _ (lv.trans l3) (h3.trans hv)⟩
end
end Robin.LocalPair.Numeric
#print axioms Robin.LocalPair.Numeric.validate

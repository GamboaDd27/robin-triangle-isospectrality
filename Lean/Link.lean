import Tables
/-! From a physical evaluation of the fixed moment records to the hypotheses
of the variational theorem. No numerical error bound is a field of the link.
Witnesses.lean proves the integral identities for all eight records. -/
namespace Robin.LocalPair.Numeric
noncomputable section
set_option maxHeartbeats 5000000
def record (s : Bool) (i : Fin 4) : Record :=
  if s then (if i=0 then recordB1 else if i=1 then recordB2 else if i=2 then recordB3 else recordB4)
  else (if i=0 then recordA1 else if i=1 then recordA2 else if i=2 then recordA3 else recordA4)

def moments (s : Bool) (i : Fin 4) := (record s i).val (lengths s)
def dU (s : Bool) (i : Fin 4) := -((moments s i).u / (record s i).m)
def dV (s : Bool) (i : Fin 4) := -((moments s i).v / (record s i).m)

theorem valid (s : Bool) (i : Fin 4) : ∃ u v, Valid (record s i) s i u v := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  cases s <;> rcases this with rfl|rfl|rfl|rfl
  · exact ⟨_,_,checkedA1⟩
  · exact ⟨_,_,checkedA2⟩
  · exact ⟨_,_,checkedA3⟩
  · exact ⟨_,_,checkedA4⟩
  · exact ⟨_,_,checkedB1⟩
  · exact ⟨_,_,checkedB2⟩
  · exact ⟨_,_,checkedB3⟩
  · exact ⟨_,_,checkedB4⟩

theorem first_column (i : Fin 3) : |dU false i.castSucc-colA i| ≤ 0.000001 := by
  have h : |(moments false i.castSucc).u/(record false i.castSucc).m - (-colA i)| ≤
      0.000001 := by
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl
    · rw [show colA 0 = -59.444378 from rfl,neg_neg]
      exact checkedA1.du
    · rw [show colA 1 = -104.435408 from rfl,neg_neg]
      exact checkedA2.du
    · rw [show colA 2 = -143.729400 from rfl,neg_neg]
      exact checkedA3.du
  unfold dU
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem second_column (i : Fin 3) : |-dU true i.castSucc-colB i| ≤ 0.000001 := by
  rw [dU,neg_neg]
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact checkedB1.du
  · exact checkedB2.du
  · exact checkedB3.du

theorem third_column (i : Fin 3) : |-dV true i.castSucc-colC i| ≤ 0.000001 := by
  rw [dV,neg_neg]
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact checkedB1.dv
  · exact checkedB2.dv
  · exact checkedB3.dv

variable {H E F G : Type} [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {s : Bool} {w : Reference H}

def q (w : Reference H) (s : Bool) (x : V) := w.q 1 (path s x)

structure Eval (w : Reference H) (s : Bool) (T : H →ₗ[ℝ] G) (i : Fin 4) where
  f : H
  error : G
  unit : w.M f f = 1
  quotient : q w s 0 f f = (moments s i).q/(record s i).m
  residual : ‖error‖^2 = (moments s i).err
  green : ∀ g, Real.sqrt (record s i).m * (q w s 0 f g-center s i*w.M f g) =
    inner ℝ error (T g)

def Eval.flux {i : Fin 4} {T : H →ₗ[ℝ] G} (p : Eval w s T i) :
    Flux w.M (q w s 0) T s i where
  f := p.f
  m := (record s i).m
  size := by obtain ⟨_,_,h⟩ := valid s i; exact h.size
  unit := p.unit
  base := by obtain ⟨_,_,h⟩ := valid s i; rw [p.quotient]; exact h.base
  error := p.error
  bound := by obtain ⟨_,_,h⟩ := valid s i; rw [p.residual]; exact h.flux
  green := p.green

structure Realization (E F G : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (w : Reference H) (s : Bool) where
  base : Model w.M (q w s 0)
  symm : ∀ x ∈ Cube, Sym (q w s x)
  spectral : ∀ x ∈ Cube, ∃ μ, Nonempty (System w.M (q w s x) μ)
  cuts : ∀ x ∈ Cube, Partition w.M (q w s x)
  T : H →ₗ[ℝ] G
  norm : ∀ v, ‖T v‖^2 = q w s 0 v v + 4*w.M v v
  eval : ∀ i, Eval w s T i
  pull : ∀ x ∈ Cube, ∀ y ∈ Cube, ∀ f,
    Pull E F (dist y x) (q w s x f f) (q w s y f f)
  slope : ∀ x, ∀ hx : x ∈ Cube, ∀ i,
    (pull 0 zero_cube x hx (eval i).f).slope = inc s (dU s i) (dV s i) x

def Realization.basis (b : Realization E F G w s) (x : V) (hx : x ∈ Cube) :
    System w.M (q w s x) (w.eigen 1 (path s x)) := by
  let μ := (b.spectral x hx).choose
  let t : System w.M (q w s x) μ := Classical.choice (b.spectral x hx).choose_spec
  have he : w.eigen 1 (path s x) = μ := funext t.minmax
  rw [he]
  exact t

def Realization.family (b : Realization E F G w s) :
    Family H E F G (w.eigen 1) (path s) s where
  M := w.M
  Q := q w s
  base := b.base
  symm := b.symm
  basis := b.basis
  cuts := b.cuts
  T := b.T
  norm := b.norm
  witness i := (b.eval i).flux
  pull := b.pull
  du := dU s
  dv := dV s
  derivative := b.slope

theorem Realization.fits (b : Realization E F G w s) : Fits w b.family :=
  ⟨rfl,fun _ _ => rfl⟩

theorem localized_positive (a : Realization E F G w false) (b : Realization E F G w true) :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let P := α⁻¹ • A x
      let R := α⁻¹ • B x
      Chart P ∧ Chart R ∧ P 2 = 0 ∧ 0 < R 2 ∧ DifferentShapes P R ∧
      R 0 * R 1 < P 0 * P 1 ∧
      (∀ i : Fin 3, w.eigen α P i.val = w.eigen α R i.val) ∧
      0.04828627 * α^2 < w.eigen α R 3 - w.eigen α P 3 := by
  have c : Coefficients a.family b.family :=
    ⟨first_column,second_column,third_column⟩
  obtain ⟨x,hx,k⟩ := all_positive w a.family b.family c a.fits b.fits
  refine ⟨x,hx,?_⟩
  intro α ha
  obtain ⟨p,r,i,j,d,t,h,_⟩ := k α ha
  refine ⟨p,r,i,j,d,t,h,?_⟩
  have g := uniform_fourth a.family b.family hx
  obtain ⟨ca,cb,_⟩ := geometry hx
  rw [w.dilate ha cb (b.fits.system x hx),w.dilate ha ca (a.fits.system x hx)]
  rw [←mul_sub,mul_comm 0.04828627]
  exact mul_lt_mul_of_pos_left g (sq_pos_of_pos ha)

end
end Robin.LocalPair.Numeric
#print axioms Robin.LocalPair.Numeric.localized_positive

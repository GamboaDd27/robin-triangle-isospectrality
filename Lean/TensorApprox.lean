import TraceEstimate
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
/-! Uniform scalar approximation on the closed unit square. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

def box : Set Pt := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
instance : CompactSpace box := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

inductive Alg : (Pt → ℝ) → Prop
| basis (i j : ℕ) : Alg (mon i j)
| add {f g} (hf : Alg f) (hg : Alg g) : Alg (f+g)
| scale (r : ℝ) {f} (hf : Alg f) : Alg (r • f)

variable {f g : Pt → ℝ}
theorem Alg.cont (h : Alg f) : Continuous f := by
  induction h with
  | basis i j => unfold mon; fun_prop
  | add _ _ a b => exact a.add b
  | scale r _ a => exact continuous_const.smul a

theorem Alg.k (r : ℝ) : Alg (fun _ => r) := by
  have e : (fun _ : Pt => r) = r • mon 0 0 := by ext; simp [mon]
  rw [e]
  exact scale r (basis _ _)

theorem Alg.mulBasis (h : Alg f) (i j : ℕ) : Alg (f * mon i j) := by
  induction h with
  | basis k l =>
    have e : mon k l * mon i j = mon (k+i) (l+j) := by
      ext
      simp only [Pi.mul_apply,mon,pow_add]
      ring
    rw [e]
    exact basis _ _
  | add _ _ a b => rw [add_mul]; exact add a b
  | scale r _ a => rw [smul_mul_assoc]; exact scale r a

theorem Alg.mul (h : Alg f) (k : Alg g) : Alg (f*g) := by
  induction k with
  | basis i j => exact h.mulBasis i j
  | add _ _ a b => rw [mul_add]; exact add a b
  | scale r _ a => rw [mul_smul_comm]; exact scale r a

def polynomials : Subalgebra ℝ C(box,ℝ) where
  carrier := {u | ∃ f, Alg f ∧ ∀ z : box, u z = f z}
  add_mem' := by
    rintro _ _ ⟨f,h,e⟩ ⟨g,k,d⟩
    exact ⟨_,h.add k,fun z => by exact congrArg₂ (· + ·) (e z) (d z)⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,e⟩ ⟨g,k,d⟩
    exact ⟨_,h.mul k,fun z => by exact congrArg₂ (· * ·) (e z) (d z)⟩
  algebraMap_mem' := fun r => ⟨_,Alg.k r,fun _ => rfl⟩
  one_mem' := ⟨_,Alg.k 1,fun _ => rfl⟩
  zero_mem' := ⟨_,Alg.k 0,fun _ => rfl⟩

theorem separates : polynomials.SeparatesPoints := by
  intro x y h
  by_cases e : x.val.1 = y.val.1
  · let s : C(box,ℝ) := ⟨fun z => z.val.2,by fun_prop⟩
    have k : s ∈ polynomials := ⟨_,Alg.basis 0 1,fun z => by simp [mon,s]⟩
    exact ⟨_,⟨s,k,rfl⟩,fun d => h (Subtype.ext (Prod.ext e d))⟩
  · let s : C(box,ℝ) := ⟨fun z => z.val.1,by fun_prop⟩
    have k : s ∈ polynomials := ⟨_,Alg.basis 1 0,fun z => by simp [mon,s]⟩
    exact ⟨_,⟨s,k,rfl⟩,e⟩

def Close (ε : ℝ) (f g : Pt → ℝ) := ∀ z ∈ box, ‖f z-g z‖ ≤ ε
theorem approx (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ g, Alg g ∧ Close ε f g := by
  let u : C(box,ℝ) := ⟨fun z => f z, hf.comp continuous_subtypeVal⟩
  obtain ⟨g,d⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    polynomials separates u ε he
  obtain ⟨q,hq,e⟩ := g.property
  refine ⟨q,hq,fun z hz => ?_⟩
  have b := ((g.val-u).norm_coe_le_norm ⟨z,hz⟩).trans d.le
  change ‖g.val ⟨z,hz⟩ - f z‖ ≤ ε at b
  rw [e] at b
  rw [norm_sub_rev]
  exact b
end
end Robin.Sobolev

import JetLimit
/-! Integrate polynomial approximants in one or both variables.
Every primitive is controlled by the uniform error on the square. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open intervalIntegral
def ix (p : Pt → ℝ) (z : Pt) := ∫ s in (0:ℝ)..z.1, p (s,z.2)
def iy (p : Pt → ℝ) (z : Pt) := ∫ t in (0:ℝ)..z.2, p (z.1,t)
def ax (p : Pt → ℝ) (z : Pt) := p (z.1,0)
def ay (p : Pt → ℝ) (z : Pt) := p (0,z.2)

variable {p q : Pt → ℝ}
theorem cx (h : Continuous p) : Continuous (ix p) := by
  unfold ix
  refine continuous_parametric_intervalIntegral_of_continuous
    (f:=fun z : Pt => fun s => p (s,z.2)) ?_ continuous_fst
  unfold Function.uncurry
  fun_prop
theorem cy (h : Continuous p) : Continuous (iy p) := by
  unfold iy
  refine continuous_parametric_intervalIntegral_of_continuous
    (f:=fun z : Pt => fun t => p (z.1,t)) ?_ continuous_snd
  unfold Function.uncurry
  fun_prop

theorem ix_add (h : Continuous p) (k : Continuous q) : ix (p+q) = ix p + ix q := by
  ext z
  exact intervalIntegral.integral_add
    ((show Continuous (fun x => p (x,z.2)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => q (x,z.2)) by fun_prop).intervalIntegrable _ _)
theorem iy_add (h : Continuous p) (k : Continuous q) : iy (p+q) = iy p + iy q := by
  ext z
  exact intervalIntegral.integral_add
    ((show Continuous (fun y => p (z.1,y)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun y => q (z.1,y)) by fun_prop).intervalIntegrable _ _)
theorem ix_scale (r : ℝ) (p : Pt → ℝ) : ix (r • p) = r • ix p := by
  ext z
  exact integral_const_mul r (fun x => p (x,z.2))
theorem iy_scale (r : ℝ) (p : Pt → ℝ) : iy (r • p) = r • iy p := by
  ext z
  exact integral_const_mul r (fun y => p (z.1,y))

theorem ix_m (i j : ℕ) : ix (mon i j) = ((i:ℝ)+1)⁻¹ • mon (i+1) j := by
  ext z
  simp only [ix,mon,intervalIntegral.integral_mul_const,ipower,Pi.smul_apply,smul_eq_mul]
  ring
theorem iy_m (i j : ℕ) : iy (mon i j) = ((j:ℝ)+1)⁻¹ • mon i (j+1) := by
  ext z
  simp only [iy,mon,intervalIntegral.integral_const_mul,ipower,Pi.smul_apply,smul_eq_mul]
  ring

theorem basis_pair (i j : ℕ) :
    Admits (ix (iy (mon i j))) (iy (mon i j)) (ix (mon i j)) := by
  rw [iy_m,ix_scale,ix_m,ix_m]
  have h := ((monoJet (i+1) (j+1)).scale ((i:ℝ)+1)⁻¹).scale ((j:ℝ)+1)⁻¹
  have hi : (i:ℝ)+1 ≠ 0 := by positivity
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  simp only [Nat.cast_succ,Nat.add_sub_cancel,inv_smul_smul₀ hi] at h
  rw [smul_comm (((j:ℝ)+1)⁻¹) (((i:ℝ)+1)⁻¹) (((j:ℝ)+1) • mon (i+1) j),
    inv_smul_smul₀ hj] at h
  exact h

theorem alg_pair (hp : Alg p) : Admits (ix (iy p)) (iy p) (ix p) := by
  induction hp with
  | basis i j => exact basis_pair i j
  | add a b ha hb =>
    rw [iy_add a.cont b.cont,ix_add (cy a.cont) (cy b.cont),ix_add a.cont b.cont]
    exact ha.add hb
  | scale r _ h =>
    rw [iy_scale,ix_scale,ix_scale]
    exact h.scale r

theorem alg_x (hp : Alg p) : Admits (ix (ax p)) (ax p) 0 := by
  induction hp with
  | basis i j =>
    have e : ax (mon i j) = ((0:ℝ)^j) • mon i 0 := by
      ext z; simp [mon,ax,mul_comm]
    rw [e,ix_scale,ix_m]
    have hi : (i:ℝ)+1 ≠ 0 := by positivity
    simpa only [Nat.cast_succ,Nat.add_sub_cancel,Nat.cast_zero,zero_smul,smul_zero,
      inv_smul_smul₀ hi] using ((monoJet (i+1) 0).scale ((i:ℝ)+1)⁻¹).scale ((0:ℝ)^j)
  | @add p q a b ha hb =>
    have h := a.cont
    have k := b.cont
    change Admits (ix (ax p + ax q)) (ax p + ax q) 0
    rw [ix_add (by unfold ax; fun_prop) (by unfold ax; fun_prop)]
    simpa only [add_zero] using ha.add hb
  | @scale r p _ h =>
    change Admits (ix (r • ax p)) (r • ax p) 0
    rw [ix_scale]
    simpa only [smul_zero] using h.scale r

theorem alg_y (hp : Alg p) : Admits (iy (ay p)) 0 (ay p) := by
  induction hp with
  | basis i j =>
    have e : ay (mon i j) = ((0:ℝ)^i) • mon 0 j := by
      ext z; simp [mon,ay]
    rw [e,iy_scale,iy_m]
    have hj : (j:ℝ)+1 ≠ 0 := by positivity
    simpa only [Nat.cast_succ,Nat.add_sub_cancel,Nat.cast_zero,zero_smul,smul_zero,
      inv_smul_smul₀ hj] using ((monoJet 0 (j+1)).scale ((j:ℝ)+1)⁻¹).scale ((0:ℝ)^i)
  | @add p q a b ha hb =>
    have h := a.cont
    have k := b.cont
    change Admits (iy (ay p + ay q)) 0 (ay p + ay q)
    rw [iy_add (by unfold ay; fun_prop) (by unfold ay; fun_prop)]
    simpa only [add_zero] using ha.add hb
  | @scale r p _ h =>
    change Admits (iy (r • ay p)) 0 (r • ay p)
    rw [iy_scale]
    simpa only [smul_zero] using h.scale r
end
end Robin.Sobolev

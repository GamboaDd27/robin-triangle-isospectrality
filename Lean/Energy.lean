import Domain
/-! The shifted energy graph and the resulting spectral expansion on every chart. -/
namespace Robin.Tri
open Robin.LocalPair Robin.Poly
noncomputable section
set_option maxHeartbeats 5000000
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
def six (a b c d e f : Z) : Vec 6 Z := WithLp.toLp 2 ![a,b,c,d,e,f]
omit [InnerProductSpace ℝ Z] in
theorem six_sq (a b c d e f : Z) :
    ‖six a b c d e f‖^2 = ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2+‖e‖^2+‖f‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_six]
  rfl
theorem six_inner (a b c d e f u v w x y z : Z) :
    inner ℝ (six a b c d e f) (six u v w x y z) =
    inner ℝ a u + inner ℝ b v + inner ℝ c w + inner ℝ d x + inner ℝ e y + inner ℝ f z := by
  rw [PiLp.inner_apply,Fin.sum_univ_six]
  rfl

namespace Domain
variable (d : Domain H Z)
def graph (p : V) : H →L[ℝ] Vec 6 Z where
  toFun f := six (gx p (d.s f)) (gy p (d.s f) (d.t f)) ((2:ℝ) • d.m f)
    (Real.sqrt (ρ p 0) • d.tr 0 f) (Real.sqrt (ρ p 1) • d.tr 1 f) (Real.sqrt (ρ p 2) • d.tr 2 f)
  map_add' := by
    intro f g
    ext i
    fin_cases i <;> simp [six,gx,gy,smul_add]; abel
  map_smul' := by
    intro k f
    ext i
    fin_cases i <;> simp [six,gx,gy,smul_add,smul_smul,mul_comm]
  cont := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [gx,gy] <;> fun_prop

theorem graph_apply (p : V) (f : H) : d.graph p f = six (gx p (d.s f)) (gy p (d.s f) (d.t f)) ((2:ℝ) • d.m f)
    (Real.sqrt (ρ p 0) • d.tr 0 f) (Real.sqrt (ρ p 1) • d.tr 1 f) (Real.sqrt (ρ p 2) • d.tr 2 f) := rfl

theorem graph_inner (p : V) (f g : H) :
    inner ℝ (d.graph p f) (d.graph p g) = d.ref.q 1 p f g + 4*d.ref.M f g := by
  have h (i : Fin 3) : Real.sqrt (ρ p i) * Real.sqrt (ρ p i) = ρ p i :=
    Real.mul_self_sqrt (norm_nonneg _)
  simp only [graph_apply,six_inner,real_inner_smul_left,
    real_inner_smul_right,form,grad,two_inner,Fin.sum_univ_three,←mul_assoc,h]
  change _ = _ + 4 * inner ℝ (d.m f) (d.m g)
  ring

theorem graph_sq (p : V) (f : H) :
    ‖d.graph p f‖^2 = d.ref.q 1 p f f + 4*d.ref.M f f := by
  rw [←real_inner_self_eq_norm_sq,graph_inner]

theorem lower {p : V} (hp : Chart p) (f : H) :
    ‖f‖ ≤ (1 + p 0 + |p 2| + p 1 + ∑ i : Fin 3, (Real.sqrt (ρ p i))⁻¹)*‖d.graph p f‖ := by
  have u := hp.1
  have v := hp.2.1
  let a := gx p (d.s f)
  let b := gy p (d.s f) (d.t f)
  let K := ‖d.graph p f‖
  have h : ‖a‖^2 + ‖b‖^2 + 4*‖d.m f‖^2 ≤ K^2 := by
    unfold K
    rw [graph_sq,diag,grad,two_sq]
    change _ ≤ ‖a‖^2+‖b‖^2+_+4*inner ℝ (d.m f) (d.m f)
    rw [real_inner_self_eq_norm_sq]
    exact add_le_add_left (le_add_of_nonneg_right (Finset.sum_nonneg
      (fun i _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))) _
  have k0 : 0 ≤ K := norm_nonneg _
  have ma : ‖d.m f‖ ≤ K := by nlinarith [sq_nonneg ‖a‖,sq_nonneg ‖b‖]
  have aa : ‖a‖ ≤ K := by nlinarith [sq_nonneg ‖d.m f‖,sq_nonneg ‖b‖]
  have bb : ‖b‖ ≤ K := by nlinarith [sq_nonneg ‖d.m f‖,sq_nonneg ‖a‖]
  have rev₁ : d.s f = p 0 • a := by
    unfold a gx
    rw [smul_smul,mul_one_div,div_self u.ne',one_smul]
  have rev₂ : d.t f = p 2 • a + p 1 • b := by
    unfold a b gx gy jac
    match_scalars <;> field_simp; ring
  have s1 : ‖d.s f‖ ≤ p 0*K := by
    rw [rev₁,norm_smul,Real.norm_eq_abs,abs_of_pos u]
    exact mul_le_mul_of_nonneg_left aa u.le
  have t1 : ‖d.t f‖ ≤ |p 2| *K + p 1*K := by
    rw [rev₂]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos v]
    exact add_le_add (mul_le_mul_of_nonneg_left aa (abs_nonneg _)) (mul_le_mul_of_nonneg_left bb v.le)
  change _ ≤ _*K
  have tra (i : Fin 3) : ‖d.tr i f‖ ≤ (Real.sqrt (ρ p i))⁻¹ * K := by
    rw [←div_eq_inv_mul,le_div_iff₀ (Real.sqrt_pos.mpr (rho_pos hp i))]
    apply le_of_sq_le_sq _ k0
    rw [mul_pow,Real.sq_sqrt (rho_pos hp i).le,mul_comm]
    unfold K
    rw [graph_sq,diag]
    have h₁ : ρ p i * ‖d.tr i f‖^2 ≤ ∑ j : Fin 3, ρ p j * ‖d.tr j f‖^2 :=
      Finset.single_le_sum (f := fun j => ρ p j * ‖d.tr j f‖^2)
        (fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
    exact (h₁.trans (le_add_of_nonneg_left (sq_nonneg _))).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) ((d.model p).mass f)))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => tra i)
  rw [←Finset.sum_mul] at hh
  linarith only [d.control f,ma,s1,t1,hh]

theorem spectral [CompleteSpace H] [CompleteSpace Z] {p : V} (hp : Chart p) :
    ∃ μ, Nonempty (System d.ref.M (d.ref.q 1 p) μ) :=
  Compact.fromGraph d.m (d.graph p) d.dim d.approx d.inj (fun _ _ => rfl)
    (d.graph_inner p) _ (by have := hp.1; have := hp.2.1; positivity) (d.lower hp)

end Domain
end
end Robin.Tri
#print axioms Robin.Tri.Domain.spectral

import HOne
/-! The Rayleigh quotient in a reference chart. The volume factor UV
has been divided out of both forms. No spectral or graph inputs occur
in the min-max definition. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open Robin.LocalPair

def sideSq (p : V) : Fin 3 → ℝ :=
  ![(p 0)^2,(p 0-p 2)^2+(p 1)^2,(p 2)^2+(p 1)^2]
def area (p : V) := p 0*p 1/2
def mass (f : H1) := ‖f.val.1‖^2
def energy (α : ℝ) (p : V) (f : H1) :=
  ‖(1/p 0) • f.val.2.1‖^2 +
  ‖(-(p 2)/(p 0*p 1)) • f.val.2.1 + (1/p 1) • f.val.2.2‖^2 +
  α * ∑ i, Real.sqrt (sideSq p i)/(p 0*p 1) * ‖trace i f‖^2

/-- Eigenvalues indexed from zero, counted with multiplicity. -/
def eigen (α : ℝ) (p : V) (k : ℕ) : ℝ :=
  sInf {L | ∃ U : (Fin (k+1) → ℝ) →ₗ[ℝ] H1, ∀ c,
    mass (U c) = ∑ i, (c i)^2 ∧ energy α p (U c) ≤ L * mass (U c)}

theorem side_eq {p : V} (hp : Chart p) (i : Fin 3) :
    Real.sqrt (sideSq p i) / (p 0*p 1) = ρ p i := by
  have hj : 0 < p 0*p 1 := jp hp
  have eq : sideSq p i = (hN p i)^2 + (kN p i)^2 := by
    obtain ⟨a,b,c,d,e,f⟩ := normals hp
    fin_cases i <;> simp [sideSq,a,b,c,d,e,f,add_comm]
  have h : Tri.jac p * ρ p i = Real.sqrt ((hN p i)^2 + (kN p i)^2) :=
    congrArg Numeric.Factor.l (fac_formula hp i)
  rw [eq,←h,div_eq_iff hj.ne']
  exact mul_comm _ _

theorem mass_eq (f : Space) : mass (equiv f) = reference.ref.M f f := by
  change ‖proj 0 f‖^2 = inner ℝ (proj 0 f) (proj 0 f)
  exact (real_inner_self_eq_norm_sq _).symm

theorem energy_eq (α : ℝ) {p : V} (hp : Chart p) (f : Space) :
    energy α p (equiv f) = reference.ref.q α p f f := by
  simp only [energy,interior_entries,trace_eq,side_eq hp,Reference.q,Domain.ref,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  change _ = inner ℝ (grad p (proj 1 f) (proj 2 f)) (grad p (proj 1 f) (proj 2 f)) +
    α * ∑ i : Fin 3, ρ p i * inner ℝ (edge i f) (edge i f)
  simp only [real_inner_self_eq_norm_sq,grad,two_sq,gx,gy,Tri.jac]

theorem eigen_eq (α : ℝ) {p : V} (hp : Chart p) (k : ℕ) :
    eigen α p k = robin α p k := by
  unfold eigen robin Reference.eigen value
  congr 1
  ext L
  constructor
  · rintro ⟨U,h⟩
    refine ⟨equiv.symm.toLinearEquiv.toLinearMap.comp U,fun c => ?_⟩
    have t := h c
    rw [← equiv.apply_symm_apply (U c),mass_eq,energy_eq α hp] at t
    exact t
  · rintro ⟨U,h⟩
    refine ⟨equiv.toLinearEquiv.toLinearMap.comp U,fun c => ?_⟩
    change mass (equiv (U c)) = _ ∧ energy α p (equiv (U c)) ≤ L * mass (equiv (U c))
    rw [mass_eq,energy_eq α hp]
    exact h c
end
end Robin.Sobolev
#print axioms Robin.Sobolev.eigen_eq

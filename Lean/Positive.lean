import Affine
/-! Scaling of the positive construction on a fixed simplex. M is the
reference mass. K and D are the gradient and boundary forms after dividing
by the Jacobian. The two homogeneity identities are geometric inputs. -/
namespace Robin.LocalPair
open Finset
noncomputable section
set_option maxHeartbeats 3800000
variable {H E F G : Type} [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {S : V → ℕ → ℝ} {M Q : Form H} {μ : ℕ → ℝ}

def System.scale (b : System M Q μ) (u : ℝ) (hu : 0 ≤ u) :
    System M (u • Q) (fun i => u * μ i) where
  φ := b.φ
  ordered := fun _ _ h => mul_le_mul_of_nonneg_left (b.ordered h) hu
  ortho := b.ortho
  weak f j := by
    simp only [LinearMap.smul_apply,smul_eq_mul,b.weak,mul_assoc]
  mass := b.mass
  energy f := by
    simpa only [LinearMap.smul_apply,smul_eq_mul,mul_assoc] using (b.energy f).mul_left u

structure Reference (H : Type) [AddCommGroup H] [Module ℝ H] where
  M : Form H
  K : V → Form H
  D : V → Form H
  gradient : ∀ X, Chart X → ∀ c : ℝ, 0 < c → K (c • X) = (c^2)⁻¹ • K X
  boundary : ∀ X, Chart X → ∀ c : ℝ, 0 < c → D (c • X) = c⁻¹ • D X

namespace Reference
variable (w : Reference H)
def q (α : ℝ) (X : V) := w.K X + α • w.D X
def eigen (α : ℝ) (X : V) := value w.M (w.q α X)

theorem dilate {α : ℝ} (ha : 0 < α) {X : V} (h : Chart X)
    (b : System w.M (w.q 1 X) μ) (i : ℕ) :
    w.eigen α (α⁻¹ • X) i = α^2 * μ i := by
  have he : w.q α (α⁻¹ • X) = α^2 • w.q 1 X := by
    simp only [q,w.gradient X h _ (inv_pos.mpr ha),w.boundary X h _ (inv_pos.mpr ha),
      mul_inv_rev,inv_inv,one_smul,smul_add,smul_smul,sq]
  rw [eigen,he]
  exact (b.scale _ (sq_nonneg _)).minmax i

end Reference

structure Fits (w : Reference H) {P : V → V} {s : Bool} (a : Family H E F G S P s) : Prop where
  mass : a.M = w.M
  form : ∀ x ∈ Cube, a.Q x = w.q 1 (P x)

def Fits.system {w : Reference H} {P : V → V} {s : Bool} {a : Family H E F G S P s}
    (d : Fits w a) (x : V) (hx : x ∈ Cube) : System w.M (w.q 1 (P x)) (S (P x)) := by
  rw [← d.mass,← d.form x hx]
  exact a.basis x hx

theorem all_positive (w : Reference H) (a : Family H E F G S A false)
    (b : Family H E F G S B true) (c : Coefficients a b) (u : Fits w a) (v : Fits w b) :
    ∃ x ∈ Cube, ∀ α : ℝ, 0 < α →
      let P := α⁻¹ • A x
      let R := α⁻¹ • B x
      Chart P ∧ Chart R ∧ P 2 = 0 ∧ 0 < R 2 ∧ DifferentShapes P R ∧
      R 0 * R 1 < P 0 * P 1 ∧
      (∀ i : Fin 3, w.eigen α P i.val = w.eigen α R i.val) ∧
      0.048 * α^2 < w.eigen α R 3 - w.eigen α P 3 := by
  obtain ⟨x,hx,p,q,m,n,_,area,e,g⟩ := from_forms a b c
  refine ⟨x,hx,?_⟩
  intro α ha P R
  have h := inv_pos.mpr ha
  have hm : P 2 = 0 := by simp [P,m]
  have hn : 0 < R 2 := mul_pos h n
  refine ⟨chart_scale p h,chart_scale q h,hm,hn,?_,?_,?_,?_⟩
  · intro t _ eq
    have ht := congrFun eq 2
    simp [hm] at ht
    exact hn.ne' ht
  · simp only [R,P,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left area (sq_pos_of_pos h)]
  · intro i
    dsimp only [P,R]
    rw [w.dilate ha p (u.system x hx),w.dilate ha q (v.system x hx)]
    exact congrArg (fun z : ℝ => α^2*z) (congrFun e i)
  · dsimp only [P,R]
    rw [w.dilate ha q (v.system x hx),w.dilate ha p (u.system x hx)]
    linarith only [mul_lt_mul_of_pos_left g (sq_pos_of_pos ha)]

end
end Robin.LocalPair
#print axioms Robin.LocalPair.all_positive

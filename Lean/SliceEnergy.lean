import SliceBound
/-! Integrate the pointwise cost with the exact reference Jacobian 1-t.
Only the left and diagonal sides enter this lower bound. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
open Robin.Simplex Robin.Tri Robin.LocalPair

def px (P : V) (a : Pt → ℝ) : Pt → ℝ := (1/P 0) • a
def py (P : V) (a b : Pt → ℝ) : Pt → ℝ := (-(P 2)/Tri.jac P) • a + (1/P 1) • b
def massT (u : Pt → ℝ) := density (fun z => u z^2)
def sides (u : Pt → ℝ) (t : ℝ) := edgeSum (rowF u t)
def costT (P : V) (u a b : Pt → ℝ) (t : ℝ) :=
  massT (px P a) t + massT (py P a b) t + (1/P 0)*sides u t

variable {P : V} {u a b : Pt → ℝ}

theorem px_ct (P : V) (ha : Continuous a) : Continuous (px P a) :=
  continuous_const.smul ha
theorem py_ct (P : V) (ha : Continuous a) (hb : Continuous b) : Continuous (py P a b) :=
  (continuous_const.smul ha).add (continuous_const.smul hb)
theorem mc (hu : Continuous u) : Continuous (massT u) := density_ct (hu.pow 2)
theorem sc (hu : Continuous u) : Continuous (sides u) := by
  unfold sides edgeSum rowF atZ
  fun_prop
theorem cc (P : V) (h : Data u a b) : Continuous (costT P u a b) :=
  ((mc (px_ct P h.ca)).add (mc (py_ct P h.ca h.cb))).add
    (continuous_const.mul (sc h.cu))

theorem physicalMean (hp : Chart P) (a b : Pt → ℝ) (t : ℝ) :
    derivF a b t = P 1*J (fun z =>
      rowF (py P a b) t z + coeff P z*rowF (px P a) t z) := by
  rw [←scal]
  unfold derivF
  congr 1
  ext z
  simp only [rowF,py,px,coeff,Tri.jac,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  have h := hp.1
  have k := hp.2.1
  field_simp
  ring

theorem physicalRow (hp : Chart P) (h : Data u a b) (t : ℝ) :
    Line (rowF u t) (fun z => P 0*(1-t)*rowF (px P a) t z) := by
  convert h.hor t using 1
  ext z
  have k := hp.1
  simp only [rowF,px,Pi.smul_apply,smul_eq_mul]
  field_simp

def correction (i : Fin 4) (u a b : Pt → ℝ) (t : ℝ) :=
  (161.001-(bands i).c)*((1-t)*(meanF u t)^2 -
    ((right i-left i)^2*(20/197))*((1-t)*(derivF a b t)^2))

theorem row_bound (i : Fin 4) (s : Bool) (h : Data u a b) (t : ℝ)
    (ht : t ∈ Icc (left i) (right i)) :
    161.001 * massT u t ≤ costT (path s 0) u a b t + correction i u a b t := by
  let P := path s 0
  have hp : Chart P := path_chart s zero_cube
  have hg : P = A 0 ∨ P = B 0 := by cases s <;> simp [P,path]
  obtain ⟨hu,hv,hs⟩ := geom_bounds zero_cube P hg
  have hw : 0 ≤ 1-t := sub_nonneg.mpr (ht.2.trans (spanCuts i).2.2)
  have ha : P 0*(1-t) ≤ (bands i).a :=
    (mul_le_mul hu (sub_le_sub_left ht.1 1) hw (by norm_num)).trans (band_check i).2.1
  have hd := shear i hp hv hs (rc (px_ct P h.ca) t) (rc (py_ct P h.ca h.cb) t)
    (derivF a b t) (physicalMean hp a b t)
  exact point_cost i hp.1 hw ha (physicalRow hp h t) _ _ hd

theorem correction_bound (i : Fin 4) (h : Data u a b) :
    T i (correction i u a b) ≤ 161.001 * ((T i (density u))^2 / area i) := by
  have e := vbound i h.vert
  have c₀ := h.vert.ct
  have c₁ := h.vert.dt
  have k := (block_constants i).1
  have hn : 0 ≤ (T i (density u))^2 / area i :=
    div_nonneg (sq_nonneg _) (area_pos i).le
  unfold correction
  rw [ts,tmn,ts]
  · unfold density at *
    linarith only [mul_le_mul_of_nonneg_left e k.le,
      mul_nonneg (band_check i).1.c0 hn]
  all_goals fun_prop

theorem integrated_cost (i : Fin 4) (s : Bool) (h : Data u a b) :
    161.001 * T i (massT u) ≤ T i (costT (path s 0) u a b) +
      161.001*((T i (density u))^2/area i) := by
  have hc : Continuous (correction i u a b) := by
    have h₁ := h.vert.ct
    have h₂ := h.vert.dt
    unfold correction
    fun_prop
  apply le_trans _ (add_le_add_right (correction_bound i h) _)
  rw [←ts,←tp i (cc _ h) hc]
  exact intervalIntegral.integral_mono_on (spanCuts i).2.1.le
    ((continuous_const.mul (mc h.cu)).intervalIntegrable _ _)
    (((cc _ h).add hc).intervalIntegrable _ _) (row_bound i s h)

theorem summed {F : Space} (s : Bool) (h : Shows F u a b) :
    161.001 * centeredMass F ≤ J (costT (path s 0) u a b) := by
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => integrated_cost i s h.toData)
  rw [← Finset.mul_sum,combine (mc h.cu),Finset.sum_add_distrib,
    combine (cc _ h.toData),←Finset.mul_sum] at e
  unfold centeredMass
  rw [h.val.bulk h.cu]
  simp_rw [readMeans h.val h.cu]
  change 161.001 * (J (massT u)-∑ i, (T i (density u))^2/area i) ≤ _
  linarith only [e]
end
end Robin.Section

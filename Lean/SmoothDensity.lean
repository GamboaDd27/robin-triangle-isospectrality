import Primitives
/-! Approximate the two initial derivatives and the mixed derivative
uniformly. Integrating the approximants reconstructs the entire jet. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

open intervalIntegral
variable {p q u a b r : Pt → ℝ} {ε : ℝ}

theorem primitive_close {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ‖f x-g x‖ ≤ ε) (he : 0 < ε) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(∫ x in (0:ℝ)..t, f x)-(∫ x in (0:ℝ)..t, g x)‖ ≤ ε := by
  rw [←intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have le : ε * |t-0| ≤ ε := by
    rw [sub_zero,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right he.le ht.2
  apply le_trans _ le
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le ht.1] at hx
  exact h x ⟨hx.1.le,hx.2.trans ht.2⟩

theorem Close.ix' (h : Close ε p q) (hp : Continuous p) (hq : Continuous q)
    (he : 0 < ε) : Close ε (ix p) (ix q) :=
  fun z hz => primitive_close (f:=fun s => p (s,z.2)) (g:=fun s => q (s,z.2))
    (by fun_prop) (by fun_prop) (fun s hs => h (s,z.2) ⟨hs,hz.2⟩) he hz.1

theorem Close.iy' (h : Close ε p q) (hp : Continuous p) (hq : Continuous q)
    (he : 0 < ε) : Close ε (iy p) (iy q) :=
  fun z hz => primitive_close (f:=fun t => p (z.1,t)) (g:=fun t => q (z.1,t))
    (by fun_prop) (by fun_prop) (fun t ht => h (z.1,t) ⟨hz.1,ht⟩) he hz.2

theorem lift_pair (hp : Continuous p) : Admits (ix (iy p)) (iy p) (ix p) := by
  apply jet_limit (cx (cy hp)) (cy hp) (cx hp)
  intro ε he
  obtain ⟨q,h,e⟩ := approx hp he
  have hy := e.iy' hp h.cont he
  exact ⟨_,_,_,alg_pair h,hy.ix' (cy hp) (cy h.cont) he,hy,e.ix' hp h.cont he⟩

theorem lift_x (hp : Continuous p) : Admits (ix (ax p)) (ax p) 0 := by
  have cp : Continuous (ax p) := by unfold ax; fun_prop
  apply jet_limit (cx cp) cp continuous_const
  intro ε he
  obtain ⟨q,h,e⟩ := approx hp he
  have hq := h.cont
  have a : Close ε (ax p) (ax q) := fun z hz => e _ ⟨hz.1,le_rfl,zero_le_one⟩
  exact ⟨_,_,_,alg_x h,a.ix' cp (by unfold ax; fun_prop) he,a,
    fun _ _ => by change ‖(0:ℝ)-0‖ ≤ ε; rw [sub_zero,norm_zero]; exact he.le⟩

theorem lift_y (hp : Continuous p) : Admits (iy (ay p)) 0 (ay p) := by
  have cp : Continuous (ay p) := by unfold ay; fun_prop
  apply jet_limit (cy cp) continuous_const cp
  intro ε he
  obtain ⟨q,h,e⟩ := approx hp he
  have hq := h.cont
  have a : Close ε (ay p) (ay q) := fun z hz => e _ ⟨⟨le_rfl,zero_le_one⟩,hz.2⟩
  exact ⟨_,_,_,alg_y h,a.iy' cp (by unfold ay; fun_prop) he,
    fun _ _ => by change ‖(0:ℝ)-0‖ ≤ ε; rw [sub_zero,norm_zero]; exact he.le,a⟩

structure RegularJet (u a b r : Pt → ℝ) : Prop where
  cu : Continuous u
  ca : Continuous a
  cb : Continuous b
  cr : Continuous r
  dx : ∀ x y, HasDerivAt (fun s => u (s,y)) (a (x,y)) x
  dy : ∀ x y, HasDerivAt (fun t => u (x,t)) (b (x,y)) y
  dxy : ∀ x y, HasDerivAt (fun t => a (x,t)) (r (x,y)) y
  dyx : ∀ x y, HasDerivAt (fun s => b (s,y)) (r (x,y)) x

theorem recoverX (hp : Continuous p)
    (h : ∀ x y, HasDerivAt (fun s => u (s,y)) (p (x,y)) x) : ay u + ix p = u := by
  ext z
  have e := integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=z.1)
    (f:=fun s => u (s,z.2)) (f':=fun s => p (s,z.2)) (fun x _ => h x z.2)
    ((show Continuous (fun s => p (s,z.2)) by fun_prop).intervalIntegrable _ _)
  simp only [Pi.add_apply,ay,ix,e,add_sub_cancel]

theorem recoverY (hp : Continuous p)
    (h : ∀ x y, HasDerivAt (fun t => u (x,t)) (p (x,y)) y) : ax u + iy p = u := by
  ext z
  have e := integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=z.2)
    (f:=fun t => u (z.1,t)) (f':=fun t => p (z.1,t)) (fun t _ => h z.1 t)
    ((show Continuous (fun t => p (z.1,t)) by fun_prop).intervalIntegrable _ _)
  simp only [Pi.add_apply,ax,iy,e,add_sub_cancel]

theorem realizes (h : RegularJet u a b r) : Admits u a b := by
  have ca := h.ca
  have cb := h.cb
  have ea := recoverY h.cr h.dxy
  have eb := recoverX h.cr h.dyx
  have eu : (fun _ : Pt => u (0,0)) + iy (ay b) = ay u :=
    recoverY (u:=ay u) (p:=ay b) (by unfold ay; fun_prop) (fun _ y => h.dy 0 y)
  have k := (((constJet (u (0,0))).add (lift_y cb)).add (lift_x ca)).add (lift_pair h.cr)
  rw [eu,add_assoc,←ix_add (p:=ax a) (q:=iy r) (by unfold ax; fun_prop) (cy h.cr),
    ea,recoverX ca h.dx] at k
  simpa only [zero_add,add_zero,ea,eb] using k
end
end Robin.Sobolev
#print axioms Robin.Sobolev.realizes

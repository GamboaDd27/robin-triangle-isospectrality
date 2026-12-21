import TensorApprox
/-! A uniform limit of all three interior entries has the expected edge
traces. This statement uses the actual almost-everywhere representatives. -/
namespace Robin.Sobolev
open Robin.Simplex Robin.Section Robin.Poly Robin.Tri MeasureTheory Set
noncomputable section
set_option maxHeartbeats 5000000

variable {u a b w c d : Pt → ℝ}
def baseF (u : Pt → ℝ) (z : Pt) := u (z.1,0)
def hypF (u : Pt → ℝ) (z : Pt) := u (z.1,1-z.1)
def sideF (u : Pt → ℝ) (z : Pt) := u (0,z.1)

structure Matches (f : Ambient) (u a b : Pt → ℝ) : Prop where
  m : Reads .bulk (f 0) u
  x : Reads .bulk (f 1) a
  y : Reads .bulk (f 2) b
  e : Reads .bottom (f 3) (baseF u)
  h : Reads .diagonal (f 4) (hypF u)
  s : Reads .left (f 5) (sideF u)

def Admits (u a b : Pt → ℝ) : Prop := ∃ F : Space, Matches F.val u a b

theorem Admits.add (p : Admits u a b) (q : Admits w c d) : Admits (u+w) (a+c) (b+d) := by
  obtain ⟨F,f⟩ := p
  obtain ⟨G,g⟩ := q
  exact ⟨F+G,f.m.add g.m,f.x.add g.x,f.y.add g.y,f.e.add g.e,f.h.add g.h,f.s.add g.s⟩

theorem Admits.scale (p : Admits u a b) (k : ℝ) : Admits (k • u) (k • a) (k • b) := by
  obtain ⟨F,f⟩ := p
  exact ⟨k • F,f.m.scale k,f.x.scale k,f.y.scale k,f.e.scale k,f.h.scale k,f.s.scale k⟩

theorem monoJet (i j : ℕ) :
    Admits (mon i j) ((i:ℝ) • mon (i-1) j) ((j:ℝ) • mon i (j-1)) := by
  have h := showMon i j
  refine ⟨v i j,h.val,?_,?_,?_,h.diag,h.wall⟩
  · change Reads .bulk (put .bulk (ds (arr i j))) _
    rw [derX]
    exact Reads.scale (show Reads .bulk (m _ _) _ from m_ae (i-1) j) _
  · change Reads .bulk (put .bulk (dt (arr i j))) _
    rw [derY]
    exact Reads.scale (show Reads .bulk (m _ _) _ from m_ae i (j-1)) _
  · change Reads .bottom (put .bottom (arr i j)) _
    change Reads .bottom (put .bottom (arr i j)) (fun z => z.1^i*(0:ℝ)^j)
    simpa [Reads,extR,atR,poly_arr] using ae .bottom (arr i j)

theorem constJet (r : ℝ) : Admits (fun _ => r) 0 0 := by
  have e : r • mon 0 0 = (fun _ => r) := by ext; simp [mon]
  simpa [e] using (monoJet 0 0).scale r

theorem rep_exists (r : Region) (hu : Continuous u) : ∃ f, Reads r f u := by
  have h := (compact r).measurableSet
  have hm : MemLp ((supportR r).indicator u) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.indicator h)).mpr
    have e : (fun z => ((supportR r).indicator u z)^2) =
        (supportR r).indicator (fun z => (u z)^2) := by
      ext z
      by_cases e : z ∈ supportR r <;> simp [e]
    rw [e,integrable_indicator_iff h]
    exact (hu.pow 2).continuousOn.integrableOn_compact (compact r)
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem reps (hu : Continuous u) (ha : Continuous a) (hb : Continuous b) :
    ∃ f, Matches f u a b := by
  obtain ⟨m,m'⟩ := rep_exists .bulk hu
  obtain ⟨x,x'⟩ := rep_exists .bulk ha
  obtain ⟨y,y'⟩ := rep_exists .bulk hb
  obtain ⟨r,r'⟩ := rep_exists .bottom (u:=baseF u) (by unfold baseF; fun_prop)
  obtain ⟨s,s'⟩ := rep_exists .diagonal (u:=hypF u) (by unfold hypF; fun_prop)
  obtain ⟨t,t'⟩ := rep_exists .left (u:=sideF u) (by unfold sideF; fun_prop)
  exact ⟨six m x y r s t,m',x',y',r',s',t'⟩

theorem support_box {r : Region} {z : Pt} (h : z ∈ supportR r) : z ∈ box := by
  refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
  cases r <;> simp [Simplex.top,h.1.1]

theorem read_dist {r : Region} {f g : Z} {ε : ℝ}
    (h : Reads r f u) (k : Reads r g w) (he : 0 < ε) (e : Close ε u w) :
    ‖f-g‖ ≤ ε := by
  let v := put .left (arr 0 0)
  have hv : Reads .left v (fun _ => 1) := by
    simpa [v,Reads,extR,atR,poly_arr] using ae .left (arr 0 0)
  have hn : ‖v‖ = 1 := by
    have a := Reads.wall (g:=fun _ => 1) hv continuous_const
    rw [konst] at a
    nlinarith [norm_nonneg v]
  have hh : ‖f-g‖ ≤ ‖ε • v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    unfold Reads at *
    filter_upwards [Lp.coeFn_sub f g,Lp.coeFn_smul ε v,h,k,hv] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,Pi.sub_apply,Pi.smul_apply,h₃,h₄,h₅]
    by_cases hz : z ∈ supportR r
    · have hy := support_box hz
      have h' : z ∈ supportR .left := hy
      rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem h',smul_eq_mul,mul_one,
        Real.norm_eq_abs ε,abs_of_pos he]
      exact e z hy
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,sub_zero,norm_zero]
      exact norm_nonneg _
  simpa [norm_smul,hn,Real.norm_eq_abs,abs_of_pos he] using hh

theorem jet_limit (hu : Continuous u) (ha : Continuous a) (hb : Continuous b)
    (ap : ∀ ε : ℝ, 0 < ε → ∃ w c d, Admits w c d ∧
      Close ε u w ∧ Close ε a c ∧ Close ε b d) : Admits u a b := by
  obtain ⟨f,h⟩ := reps hu ha hb
  suffices hf : f ∈ bundle from ⟨⟨f,hf⟩,h⟩
  apply (show IsClosed (bundle : Set Ambient) from Submodule.isClosed_topologicalClosure _).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hp : 0 < ε/7 := by positivity
  obtain ⟨w,c,d,⟨G,k⟩,e,e₁,e₂⟩ := ap _ hp
  have h₁ : Close (ε/7) (baseF u) (baseF w) :=
    fun z hz => e _ ⟨hz.1,le_rfl,zero_le_one⟩
  have h₂ : Close (ε/7) (hypF u) (hypF w) :=
    fun z hz => e _ ⟨hz.1,sub_nonneg.mpr hz.1.2,sub_le_self _ hz.1.1⟩
  have h₃ : Close (ε/7) (sideF u) (sideF w) :=
    fun z hz => e _ ⟨⟨le_rfl,zero_le_one⟩,hz.1⟩
  refine ⟨G.val,G.property,?_⟩
  rw [dist_eq_norm]
  have a₀ := product_control (f-G.val)
  simp only [PiLp.sub_apply] at a₀
  linarith only [he,a₀,read_dist h.m k.m hp e,read_dist h.x k.x hp e₁,read_dist h.y k.y hp e₂,
    read_dist h.e k.e hp h₁,read_dist h.h k.h hp h₂,read_dist h.s k.s hp h₃]
end
end Robin.Sobolev

import SliceData
/-! Real span induction identifies the bulk value, both derivatives and the side
traces almost everywhere with a single polynomial and its derivatives. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
open Robin.Simplex Robin.Tri Robin.LocalPair

def Reads (r : Region) (f : Z) (u : Pt → ℝ) : Prop :=
  ⇑f =ᵐ[μ] (supportR r).indicator u

variable {r : Region} {f g : Z} {u a b w c d : Pt → ℝ}
theorem Reads.add (h : Reads r f u) (k : Reads r g w) : Reads r (f+g) (u+w) := by
  unfold Reads at *
  filter_upwards [h,k,Lp.coeFn_add f g] with z e l m
  rw [m,Pi.add_apply,e,l]
  by_cases hz : z ∈ supportR r <;> simp [hz]

theorem Reads.scale (h : Reads r f u) (k : ℝ) : Reads r (k • f) (k • u) := by
  unfold Reads at *
  filter_upwards [h,Lp.coeFn_smul k f] with z e l
  rw [l,Pi.smul_apply,e]
  by_cases hz : z ∈ supportR r <;> simp [hz]

structure Shows (F : Space) (u a b : Pt → ℝ) : Prop extends Data u a b where
  val : Reads .bulk (proj 0 F) u
  ds : Reads .bulk (proj 1 F) a
  dt : Reads .bulk (proj 2 F) b
  diag : Reads .diagonal (edge 1 F) (fun z => u (z.1,1-z.1))
  wall : Reads .left (edge 2 F) (fun z => u (0,z.1))

theorem showMon (i j : ℕ) : Shows (v i j) (mon i j) (ma i j) (mb i j) := by
  refine ⟨mon_data i j,m_ae i j,ae .bulk (ds (arr i j)),ae .bulk (dt (arr i j)),?_,?_⟩
  · rw [v,side_eval]
    simpa [Reads,region,extR,atR,poly_arr,mon] using ae .diagonal (arr i j)
  · rw [v,side_eval]
    simpa [Reads,region,extR,atR,poly_arr,mon] using ae .left (arr i j)

variable {F G : Space}
theorem Shows.add (h : Shows F u a b) (k : Shows G w c d) : Shows (F+G) (u+w) (a+c) (b+d) := by
  refine ⟨h.toData.add k.toData,?_,?_,?_,?_,?_⟩
  all_goals rw [map_add]
  · exact h.val.add k.val
  · exact h.ds.add k.ds
  · exact h.dt.add k.dt
  · exact h.diag.add k.diag
  · exact h.wall.add k.wall

theorem Shows.scale (h : Shows F u a b) (k : ℝ) :
    Shows (k • F) (k • u) (k • a) (k • b) := by
  refine ⟨h.toData.scale k,?_,?_,?_,?_,?_⟩
  all_goals rw [map_smul]
  · exact h.val.scale k
  · exact h.ds.scale k
  · exact h.dt.scale k
  · exact h.diag.scale k
  · exact h.wall.scale k

theorem showPoly {n : ℕ} (hf : F ∈ layer n) : ∃ u a b, Shows F u a b := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,_,rfl⟩ := hx
    exact ⟨_,_,_,showMon i j⟩
  | zero =>
    have h := (showMon 0 0).scale 0
    rw [zero_smul] at h
    exact ⟨_,_,_,h⟩
  | add _ _ _ _ h k =>
    obtain ⟨_,_,_,h⟩ := h
    obtain ⟨_,_,_,k⟩ := k
    exact ⟨_,_,_,h.add k⟩
  | smul r _ _ h =>
    obtain ⟨_,_,_,h⟩ := h
    exact ⟨_,_,_,h.scale r⟩
end
end Robin.Section

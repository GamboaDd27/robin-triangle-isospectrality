import SliceEnergy
/-! The fourth and last inequality of the local proof is the comparison of
dy to arclength. The unused base energy is nonnegative. -/
namespace Robin.Section
open Robin.Poly Robin.Line Set intervalIntegral MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
open Robin.Simplex Robin.Tri Robin.LocalPair

variable {P : V} {F : Space} {u a b : Pt → ℝ}

theorem rho_side (_hp : Chart P) {i : Fin 3} (hi : i=1 ∨ i=2) : 1/P 0 ≤ ρ P i := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  unfold normal grad
  rw [two_sq]
  apply le_trans _ (le_add_of_nonneg_right (sq_nonneg _))
  rcases hi with rfl|rfl <;> simp [gx,rs,smul_eq_mul]

theorem readSides (h : Shows F u a b) :
    J (sides u) = ‖edge 2 F‖^2+‖edge 1 F‖^2 := by
  let L := fun t : ℝ => u (0,t)
  let R := fun t : ℝ => u (1-t,t)
  have hu := h.cu
  have hl : Continuous L := by unfold L; fun_prop
  have hr : Continuous R := by unfold R; fun_prop
  have e : (fun z : Pt => u (z.1,1-z.1)) = fun z => R (1-z.1) := by
    ext z
    simp [R]
  have hd := h.diag
  rw [e] at hd
  have s : sides u = fun t => L t^2+R t^2 := by
    ext t
    simp [sides,edgeSum,rowF,atZ,L,R]
  rw [s,Reads.wall (g:=L) h.wall hl,Reads.diag hd hr,plus] <;> fun_prop

theorem side_cost (hp : Chart P) (h : Shows F u a b) :
    (1/P 0)*J (sides u) ≤ ∑ i : Fin 3, ρ P i * ‖edge i F‖^2 := by
  rw [readSides h,Fin.sum_univ_three,mul_add,add_comm]
  have h₀ := mul_nonneg (rho_pos hp 0).le (sq_nonneg ‖edge 0 F‖)
  have h₁ := mul_le_mul_of_nonneg_right (rho_side hp (i:=1) (.inl rfl)) (sq_nonneg ‖edge 1 F‖)
  have h₂ := mul_le_mul_of_nonneg_right (rho_side hp (i:=2) (.inr rfl)) (sq_nonneg ‖edge 2 F‖)
  linarith only [h₀,h₁,h₂]

theorem energy_cost (hp : Chart P) (h : Shows F u a b) :
    J (costT P u a b) ≤ energy P F := by
  have x : Reads .bulk (gx P (proj 1 F)) (px P a) := h.ds.scale _
  have y : Reads .bulk (gy P (proj 1 F) (proj 2 F)) (py P a b) :=
    (h.ds.scale _).add (h.dt.scale _)
  unfold costT energy grad
  rw [two_sq,x.bulk (px_ct P h.ca),y.bulk (py_ct P h.ca h.cb),plus,plus,scal]
  · exact add_le_add le_rfl (side_cost hp h)
  · exact mc (px_ct P h.ca)
  · exact mc (py_ct P h.ca h.cb)
  · exact (mc (px_ct P h.ca)).add (mc (py_ct P h.ca h.cb))
  · exact continuous_const.mul (sc h.cu)

theorem all_degrees (s : Bool) (n : ℕ) (F : Space) (hf : F ∈ layer n) :
    161.001 * centeredMass F ≤ energy (path s 0) F := by
  obtain ⟨u,a,b,h⟩ := showPoly hf
  exact (summed s h).trans (energy_cost (path_chart s zero_cube) h)

theorem all_functions (s : Bool) (F : Space) :
    161.001 * centeredMass F ≤ energy (path s 0) F :=
  lifted ((byDegree s).mpr (all_degrees s)) F

end
end Robin.Section
#print axioms Robin.Section.all_degrees
#print axioms Robin.Section.all_functions

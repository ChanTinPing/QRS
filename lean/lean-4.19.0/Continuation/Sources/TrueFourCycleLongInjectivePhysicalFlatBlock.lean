module

public import TrueFourCycleLongInjectiveRelativeFlatExtend
public import TrueFourCycleLongInjectivePhysicalRowSharp
public import TrueFourCycleLongInjectivePhysicalResidualPower
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The physical block has relative accuracy proportional to the
sharper live-row error, plus the independently paid spectral power.
In particular, the weaker wheel guard is used only for this power. -/
theorem longInjective_actual_fixed_relative_block (N : ℕ) (hN : 12≤N)
    (z : TrackingState) (hi : z.index≤sharedBFLH N) (hz : physicalCompleteStateOK N z)
    (hStripe : longInjectiveStripe N z) (hδ₀ : 0≤longInjectiveDelta N z.index)
    (hδ₁ : longInjectiveDelta N z.index≤1) (u : GraphVertex z.graph)
    (η : ℝ) (hη : 0≤η)
    (hSpec : let T := liveProposals (physicalCompleteOffers N) z.graph
      ‖localLinkDiscrepancy (physicalTransition z.graph T (fun _ hq=>(mem_filter.mp hq).2)
        (sharedBFLD N z.index)) (graphLeft z.graph) (graphRight z.graph) u‖≤η)
    (q : ℕ) (x y : effectivePhysicalSpoke z.graph u) :
    let K := effectivePhysicalLink z.graph u (sharedBFLD N z.index)
    let s := (Fintype.card (effectivePhysicalSpoke z.graph u):ℝ)⁻¹
    |(K^(q+1)) x y - s| ≤ 2*longInjectiveDelta N z.index*s*(q:ℝ)*3^q+η^(q+1) := by
  intro K s
  let I := effectivePhysicalSpoke z.graph u
  letI : Nonempty I := ⟨x⟩
  let P : Matrix I I ℝ := flatLinkMatrix
  let R := K-P
  let δ := longInjectiveDelta N z.index
  let h := sharedBFLD N z.index
  have hPos : 0<h := by
    have hNN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hp := longInjective_density_pos hN hi
    dsimp [h,sharedBFLD]
    positivity
  have hRC := longInjective_physical_link_sharp_accepted_rows N hN z hi hz hStripe u
  have hRow (i : I) : rowAbs K i≤3 := by
    have H := (abs_le.mp (hRC.1 i)).2
    have hNN (j : I) : 0≤K i j := effective_physical_link_nonneg z.graph u hPos.le i j
    unfold rowAbs
    simp only [abs_of_nonneg (hNN _)]
    linarith
  have hCol (j : I) : columnAbs R j≤3 := by
    have H := (abs_le.mp (hRC.2 j)).2
    have hCard : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    have hP : ∑ i,P i j=1 := by simp [P,flatLinkMatrix,hCard]
    unfold columnAbs
    calc
      _ ≤ ∑ i,(K i j+P i j) := by
        apply sum_le_sum
        intro i _
        change |K i j-P i j|≤K i j+P i j
        have hNN : 0≤K i j := effective_physical_link_nonneg z.graph u hPos.le i j
        have hPN : 0≤P i j := by change 0≤s; positivity
        simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg hNN,abs_of_nonneg hPN] using
          abs_add_le (K i j) (-(P i j))
      _ ≤ 3 := by rw [sum_add_distrib,hP]; linarith
  have hProj := longInjective_flat_projector_errors K δ hRC.1 hRC.2
  have hSwap : K=R+P := by dsimp only [R]; abel
  have hRel := longInjective_relative_flat_block K R P s δ 3
    (by positivity) hδ₀ (by norm_num) hSwap hProj.1 hProj.2 hRow hCol q x y
  have hG := longInjective_actual_live_row hN z hi hz hStripe
  have hS : ∀ e∈z.graph.toFinset,e.1<e.2 :=
    fun e he=>(hG.2.2.2.1 e (List.mem_toFinset.mp he)).1
  let T := liveProposals (physicalCompleteOffers N) z.graph
  have hPool : ∀ q,Eligible z.graph q→q∈T :=
    degree_gate_complete_pool_of_geometry N z.graph (fun e he=>(hG.2.2.2.1 e he).2)
  have hR := longInjective_physical_residual_power z.graph T (fun _ hq=>(mem_filter.mp hq).2)
    hPool hS h u η hη hSpec (q+1) x y
  have hSplit :
      (K^(q+1)) x y-s=(K^(q+1)-R^(q+1)-P) x y+(R^(q+1)) x y := by
    simp only [Matrix.sub_apply]
    change (K^(q+1)) x y-s=(K^(q+1)) x y-(R^(q+1)) x y-s+(R^(q+1)) x y
    ring
  rw [hSplit]
  exact (abs_add_le _ _).trans (add_le_add hRel hR)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

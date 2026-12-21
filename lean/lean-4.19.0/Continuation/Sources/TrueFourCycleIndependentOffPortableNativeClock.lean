module

public import TrueFourCycleIndependentOffPortableLocalRows
public import BookPrivateCavitySameMStaticTrueDegreeGateClockMixture
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set NormedSpace MeasureTheory
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology BigOperators ENNReal
noncomputable section

/-- The stronger row bound in the exact physical catalogue; the same
offer type occurs in the stopped prefix and the gated cavity. -/
theorem off_portable_catalogue_normalized_row {N M i : ℕ} {η γ : ℝ} (G : Graph)
    (hN : 12≤N) (hM : 3≤M) (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η)
    (hG : portableBFLBeforeStrips η N M γ i G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ q∈T,Eligible G q := fun _ hq=>(mem_filter.mp hq).2
    let h := sharedBFLD N i
    let δ := bflSignedWeight M 1 0*sharedBFLζ N M γ i
    ∀ e : CutEdge G, |1-(((physicalCatalog G T hw).offers e).card:ℝ)/h|≤δ := by
  intro T hw h δ e
  have hp := portableBFL_density_ceil hN hG.1 hη hη1 hMcut
  have hp' : 0<sharedBFLp N i := (Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0<N by omega)) _).trans_le hp
  have hh : 0<h := by
    unfold h sharedBFLD
    exact mul_pos (by exact_mod_cast (show 0<N by omega)) (pow_pos hp' 2)
  have hEq : edgeHitChoices T e.val=trackingWedges (physicalCompleteOffers N) G e.val := by
    ext t
    simp [T,edgeHitChoices,liveProposals,trackingWedges,mem_offerEdges,and_assoc]
  rw [degree_gate_physical_offers_card_exact,hEq]
  have hRaw := (portableBFL_state_live hN hM hη hη1 hMcut hG).2.2.2.2 e.val
    (List.mem_toFinset.mp e.2)
  have h1 := div_le_div_of_nonneg_right hRaw hh.le
  change |((trackingWedges (physicalCompleteOffers N) G e.val).card:ℝ)-h|/h≤δ*h/h at h1
  rw [mul_div_cancel_right₀ _ hh.ne'] at h1
  have hAlg : 1-((trackingWedges (physicalCompleteOffers N) G e.val).card:ℝ)/h =
      (h-((trackingWedges (physicalCompleteOffers N) G e.val).card:ℝ))/h := by
    rw [sub_div,div_self hh.ne']
  rw [hAlg,abs_div,abs_of_pos hh,abs_sub_comm]
  exact h1

/-- The off atom is left raw. Only its conditional regular-time integral
can be put in the cavity approximation. Valid also when a=1. -/
theorem off_forced_raw_atom_and_regular_window (a : ℝ≥0∞) (t : ℝ) (F : ℝ→ℝ≥0∞) :
    degreeGateZeroClock a {0}=a ∧
    (∫⁻ s in Ioc (0:ℝ) t,F s ∂degreeGateZeroClock a) =
      (1-a)*(∫⁻ s in Ioc (0:ℝ) t,F s ∂clockMeasure) :=
  ⟨degree_gate_zero_clock_atom a,degree_gate_zero_clock_regular a t F⟩

#print axioms off_portable_catalogue_normalized_row
#print axioms off_forced_raw_atom_and_regular_window
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

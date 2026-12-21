module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshExactCompatibleFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Actual near-unit live incident row with the moving stripe,
not the weaker fixed wheel tolerance. The latter would not pay
the fresh name-restoration drift at the shared thin cutoff. -/
theorem off_short_actual_fresh_live_row (N i : ℕ) (hN : 12≤N) (G : Graph)
    (hg : offShortReleaseGood N i G) (f : CutEdge G) :
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let T := liveProposals (physicalCompleteOffers N) G
    |((offFreshIncidentOffers T f.val.1 f.val.2).card:ℝ)-h|≤offShortReleaseStripe N i*h := by
  intro h T
  have hEq : sharedBFLD N i=h := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hPos : 0<h := by
    have hCut := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hg.1.1.2.1
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hCut.2.2.1
  have hNorm := off_portable_catalogue_normalized_row G hN (show 3≤offDeepM by norm_num [offDeepM])
    (show 0≤offDeepEta by norm_num [offDeepEta]) (show offDeepEta≤1/2 by norm_num [offDeepEta])
    (show 1/(offDeepM:ℝ)≤offDeepEta by norm_num [offDeepM,offDeepEta]) hg.1.1.2 f
  rw [hEq,degree_gate_physical_offers_card_exact] at hNorm
  have hS : f.val.1≤f.val.2 :=
    (physicalCompleteGraph_labels N (hg.2.2.subset (List.mem_toFinset.mp f.property))).1.le
  have hCanon : canonicalEdge f.val.1 f.val.2=f.val :=
    Prod.ext (min_eq_left hS) (max_eq_right hS)
  have hF : offFreshIncidentOffers T f.val.1 f.val.2=edgeHitChoices T f.val := by
    ext τ
    simp [offFreshIncidentOffers,edgeHitChoices,hCanon,mem_faceEdges,and_comm]
  rw [hF]
  have hScaled := mul_le_mul_of_nonneg_right hNorm hPos.le
  rw [←abs_of_nonneg hPos.le,←abs_mul,abs_of_nonneg hPos.le,sub_mul,one_mul,div_mul_cancel₀ _ hPos.ne', abs_sub_comm] at hScaled
  exact hScaled

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

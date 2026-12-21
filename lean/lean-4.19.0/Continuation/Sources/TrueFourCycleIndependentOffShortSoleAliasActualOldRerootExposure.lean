module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedFields
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The painted endpoint set of a formal exposing resource is the
unordered endpoint set of its actual raw address. This proof reads
the final real incidence, rather than comparing arbitrary covers. -/
theorem off_short_old_actual_exposure_image
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e : Edge) (he : e∈C.graph) :
    (offExposeEndpoints e).image C.φ =
      offExposeEndpoints
        (degreeGateWordEnd (degreeGatePaintEdge C.φ (0,1))
          (degreeGateResourceAddress C hs e he)) := by
  rw [degree_gate_address_current]
  unfold offExposeEndpoints degreeGatePaintEdge RemovalTerminalLaw.canonicalEdge
  by_cases h : C.φ e.1≤C.φ e.2
  · simp [min_eq_left h,max_eq_right h]
  · have h' := (lt_of_not_ge h).le
    simp [min_eq_right h',max_eq_left h',Finset.pair_comm]

/-- For a nonempty suffix the initial pivot and the earlier actual
prefix do not change the final exposed physical edge. -/
theorem off_short_old_exposure_reroot_address
    (e f : Edge) (P : DegreeGateWord) (σ : Offer) (j : Edge)
    (W : DegreeGateWord) :
    degreeGateWordEnd e (P++(σ,j)::W)=degreeGateWordEnd f ((σ,j)::W) := by
  unfold degreeGateWordEnd
  rw [List.getLast?_append_cons, List.getLast?_cons]
  rfl

/-- The real selected equal-focus bit transports to the same
rerooted atlas carrying the private local paint. -/
theorem off_short_old_reroot_equal_exposures
    (C D : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (ht : DegreeGateTreeChart D)
    (e f e' f' : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (he' : e'∈D.graph) (hf' : f'∈D.graph)
    (P L R : DegreeGateWord) (σ : Offer) (s t : Edge)
    (hL : degreeGateResourceAddress C hs e he=P++(σ,s)::L)
    (hR : degreeGateResourceAddress C hs f hf=P++(σ,t)::R)
    (hL' : degreeGateResourceAddress D ht e' he'=(σ,s)::L)
    (hR' : degreeGateResourceAddress D ht f' hf'=(σ,t)::R)
    (hEq : (offExposeEndpoints e).image C.φ=(offExposeEndpoints f).image C.φ) :
    (offExposeEndpoints e').image D.φ=(offExposeEndpoints f').image D.φ := by
  rw [off_short_old_actual_exposure_image C hs e he,
    off_short_old_actual_exposure_image C hs f hf,hL,hR,
    off_short_old_exposure_reroot_address _ (degreeGatePaintEdge D.φ (0,1)),
    off_short_old_exposure_reroot_address _ (degreeGatePaintEdge D.φ (0,1))] at hEq
  rw [off_short_old_actual_exposure_image D ht e' he',
    off_short_old_actual_exposure_image D ht f' hf',hL',hR']
  exact hEq

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

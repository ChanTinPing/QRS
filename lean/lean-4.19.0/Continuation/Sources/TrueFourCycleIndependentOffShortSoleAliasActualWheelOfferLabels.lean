module

public import TrueFourCycleIndependentOffShortSoleAliasActualWheelSeedHost
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Every printed positive word letter retains membership in the
actual accepted host's available true offer bank. -/
theorem off_short_actual_atlas_arm_painted_types
    (C : DegreeGateCoverChart) (N : ℕ) (G : Graph)
    (hTyped : degreeGateTyped C (liveProposals (physicalCompleteOffers N) G))
    (s f : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f) :
    ∀ q∈offShortAtlasPaintArm C W,q.1∈liveProposals (physicalCompleteOffers N) G := by
  induction hW with
  | empty => simp [offShortAtlasPaintArm]
  | step ht hChild hTail ih =>
    rename_i t e f W
    intro q h
    change q∈(C.physical t,degreeGatePaintEdge C.φ e)::offShortAtlasPaintArm C W at h
    rcases List.mem_cons.mp h with rfl|h
    · exact hTyped t ht
    · exact ih q h

/-- Pull all fixed template vertex labels into Fin N directly from
the actual host edges, before the enumeration of label arrays. -/
theorem off_short_actual_wheel_label_lt_of_incident
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (V : List ℕ) (hV : ∀ v∈V,∃ e∈G.toFinset,v=e.1∨v=e.2) :
    ∀ v∈V,v<N := by
  intro v hv
  obtain ⟨e,he,h⟩ := hV v hv
  have hLabel := physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp he))
  rcases h with rfl|rfl
  · omega
  · omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

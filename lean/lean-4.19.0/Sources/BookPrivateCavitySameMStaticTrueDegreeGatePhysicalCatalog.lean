module

public import BookPrivateCavitySameMStaticTrueDegreeGateReducedMass
public import RemovalTerminalLawEarlyTracking
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_reduced_types_live (A : Finset Offer) (G : Graph) (hG : G.Nodup) (t : Offer) :
    degreeGateReducedTypes (liveProposals A G) t=liveProposals A (removeOffer G t) := by
  ext q
  simp only [degreeGateReducedTypes,liveProposals,mem_filter,eligible_after_remove_iff G hG]
  constructor
  · rintro ⟨hq,hD⟩
    exact ⟨hq.1,hq.2,fun e he hKill =>
      disjoint_left.mp hD (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hKill)⟩
  · rintro ⟨hA,hE,hS⟩
    exact ⟨⟨hA,hE⟩,disjoint_left.mpr
      (fun e he ht=>hS e (List.mem_toFinset.mp he) (List.mem_toFinset.mp ht))⟩

theorem degree_gate_live_edge_after_remove (G : Graph) (hG : G.Nodup) (t : Offer) (e : Edge)
    (he : e∈G) :
    e∈removeOffer G t ↔ e∉t.edges := by
  constructor
  · exact fun hs ht=>not_mem_remove_of_touched hG ht hs
  · exact fun ht=>remove_preserves_untouched he ht
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

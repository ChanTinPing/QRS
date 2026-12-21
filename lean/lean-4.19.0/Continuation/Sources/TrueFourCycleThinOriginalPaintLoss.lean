module

public import TrueFourCycleThinNestedNativeCoverage
public import TrueFourCycleThinOriginalSectorReadout
public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointShortEmpty
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Every repeated label is paid from a distinct positive birth of
the original native mark. The root's two labels are distinct. -/
theorem off_thin_original_paint_loss_le_positive
    (N d l r k : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let J := offNativeSelectedMarkLift N d l r k G base z hz
    let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
    U.card-(U.image C.φ).card≤degreeGateNativePositiveCount N d G z := by
  intro T C hs J U
  have hRoot : z.1.1≠z.1.2 := by
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
    obtain ⟨⟨m,n⟩,_,rfl⟩ := mem_image.mp hz
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.ne
  have hl := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
    (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
  have hr := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T
    (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
  change C.φ 0=z.1.1 at hl
  change C.φ 1=z.1.2 at hr
  let e := degreeGateBirthParent J.t
  let f := degreeGateBirthParent J.u
  have he : e∈C.graph := (C.live J.t J.ht).1
  have hf : f∈C.graph := (C.live J.u J.hu).1
  have hW : degreeGateResourceAddress C hs e he=z.2.1.1 := congrArg Prod.fst J.addrLeft
  have hV : degreeGateResourceAddress C hs f hf=z.2.1.2 := congrArg Prod.fst J.addrRight
  obtain ⟨_,_,hL,hR,hK⟩ := longInjective_native_sector_unpack N d l r k G z hz
  have hT : degreeGateTyped C T := degree_gate_layers_typed
    (degreeGateCoverStart z.1.1 z.1.2 base) T (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hSize := off_native_chart_loss_le_positive_births C hs
    (degree_gate_unique_top_layers T z.1.1 z.1.2 base d) T hT e f he hf k
    (by rwa [hl,hr]) (by rw [hW,hV]; exact hK)
  change U.card-(U.image C.φ).card≤_ at hSize
  rw [hW,hV,hL,hR] at hSize
  rwa [off_thin_native_cell_positive_count N d l r k G z hz]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

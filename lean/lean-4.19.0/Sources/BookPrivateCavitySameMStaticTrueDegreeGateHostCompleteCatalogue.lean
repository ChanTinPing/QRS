module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedIncidence
public import BookPrivateCavityPhysicalComplete
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_complete_host_catalogue_regular (N : ℕ) :
    let g := physicalCompleteGraph N
    let A := physicalCompleteOffers N
    let T := liveProposals A g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    ∀ e : CutEdge g,((physicalCatalog g T hw).offers e).card=N-2 := by
  intro g A T hw e
  have hMem : e.1∈g := List.mem_toFinset.mp e.2
  have H := physicalCompleteGraph_labels N hMem
  let a : Fin N := ⟨e.1.1,H.1.trans H.2⟩
  let b : Fin N := ⟨e.1.2,H.2⟩
  have hne : a≠b := fun h=>H.1.ne (congrArg Fin.val h)
  have hEq : canonicalEdge a.val b.val=e.1 := by
    exact Prod.ext (min_eq_left H.1.le) (max_eq_right H.1.le)
  have hW := bflRole_complete_wedges a b hne g A (fun _=>mem_physicalCompleteOffers)
    (fun _ he=>(physicalCompleteGraph_labels N he).1) (physicalCompleteGraph_pair N)
  rw [hEq,allPairWedges_eq_live A g e.1 hMem] at hW
  rw [←card_map (f:=(⟨Subtype.val,Subtype.val_injective⟩ : CutFace T ↪ Offer)),
    degree_gate_physical_offer_support_map]
  change (T.filter (fun q=>e.1∈q.edges)).card=N-2
  have hc : T.filter (fun q=>e.1∈q.edges)=trackingWedges A g e.1 := by
    unfold T liveProposals trackingWedges
    rw [filter_filter]
  rw [hc]
  exact hW

end
end JSP960.BookPrivateCavity

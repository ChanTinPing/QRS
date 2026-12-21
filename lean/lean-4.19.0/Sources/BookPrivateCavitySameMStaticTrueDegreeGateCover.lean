module

public import BookPrivateCavitySameMStaticTrueDegreeGateTaylor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open MeasureTheory
open scoped BigOperators Classical Interval
noncomputable section
local instance : BEq Edge := instBEqOfDecidableEq

def degreeGateFiltered (G : Graph) (S : Finset Offer) : Graph :=
  G.filter (fun e=>decide (∀ t∈S,e∉t.edges))

theorem degree_gate_filter_empty (G : Graph) : degreeGateFiltered G ∅=G := by simp [degreeGateFiltered]

theorem degree_gate_filter_singleton (G : Graph) (hG : G.Nodup) (t : Offer) :
    degreeGateFiltered G {t}=removeOffer G t := by
  unfold removeOffer
  rw [((hG.erase _).erase _).erase_eq_filter,(hG.erase _).erase_eq_filter,hG.erase_eq_filter,
    List.filter_filter,List.filter_filter]
  unfold degreeGateFiltered
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  simp [Offer.edges,ne_comm,and_left_comm,and_assoc]
  tauto

def degreeGateCoverPay (T : Finset Offer) (q : Graph→ℝ) (G : Graph) (S : Finset Offer) : ℝ :=
  degreeCoverValue T q (degreeGateFiltered G S)

def degreeGateGroup {τ : Type*} [DecidableEq τ] (T : Finset Offer) (G : Graph)
    (type : Offer→τ) (t : τ) : List Offer :=
  ((liveProposals T G).filter (fun o=>type o=t)).toList

theorem degree_gate_cover_sum_cancel {τ : Type*} [DecidableEq τ] (T : Finset Offer)
    (G : Graph) (hG : G.Nodup) (q : Graph→ℝ) (type : Offer→τ) (C : Finset τ)
    (hType : ∀ t∈liveProposals T G,type t∈C) :
    (∑ c∈C,((degreeGateGroup T G type c).map fun t=>
      degreeGateCoverPay T q G {t}-degreeGateCoverPay T q G ∅).sum)=0 := by
  have hL (c : τ) :
      ((degreeGateGroup T G type c).map fun t=>degreeGateCoverPay T q G {t}-degreeGateCoverPay T q G ∅).sum =
      ∑ t∈(liveProposals T G).filter (fun o=>type o=c),
        (degreeCoverValue T q (removeOffer G t)-degreeCoverValue T q G) := by
    unfold degreeGateGroup
    rw [←List.sum_toFinset _ (nodup_toList _),toList_toFinset]
    apply sum_congr rfl
    intro t _
    simp only [degreeGateCoverPay,degree_gate_filter_singleton G hG,degree_gate_filter_empty]
  rw [sum_congr rfl (fun c _=>hL c),sum_fiberwise_of_maps_to hType]
  exact degree_gate_single_cover_generator_zero T q G

/-- The uniform type-deletion generator of the finite cover equals
the integrated synchronized curvature. All first-order occurrence
terms cancel by the true priority-scan first-step identity. -/
theorem degree_gate_cover_curvature_generator {τ : Type*} [DecidableEq τ] (T : Finset Offer)
    (G : Graph) (hG : G.Nodup) (q : Graph→ℝ) (type : Offer→τ) (C : Finset τ)
    (hType : ∀ t∈liveProposals T G,type t∈C) :
    let A := degreeGateGroup T G type
    let pay := degreeGateCoverPay T q G
    ((∑ c∈C,(pay (A c).toFinset-pay ∅))/(C.card:ℝ)) =
      (∑ c∈C,∫ a in (0:ℝ)..1,(1-a)*degreeGateCurv pay (A c) ∅ a)/(C.card:ℝ) := by
  intro A pay
  exact congrArg (fun w : ℝ=>w/(C.card:ℝ))
    (degree_gate_taylor_grouped C A pay (degree_gate_cover_sum_cancel T G hG q type C hType))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

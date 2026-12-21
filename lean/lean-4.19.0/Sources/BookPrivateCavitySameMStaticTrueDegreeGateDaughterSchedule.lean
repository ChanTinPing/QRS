module

public import BookPrivateCavitySameMStaticTrueDegreeGateLogicalClocks
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

abbrev degreeGateDropCandidate (q : DegreeGateWordOffer) : DegreeGateWordOffer := (q.1.tail,q.2)

def degreeGateDaughterSchedule (t : Offer) (r : Edge) (A : List DegreeGateWordOffer) :
    List DegreeGateWordOffer :=
  (A.filter (fun q=>decide (List.IsPrefix [(t,r)] q.1))).map degreeGateDropCandidate

theorem degree_gate_prepend_drop (t : Offer) (r : Edge) (q : DegreeGateWordOffer)
    (hq : List.IsPrefix [(t,r)] q.1) :
    degreeGatePrependCandidate [(t,r)] (degreeGateDropCandidate q)=q := by
  obtain ⟨w,hw⟩ := hq
  obtain ⟨v,z⟩ := q
  change (t,r)::w=v at hw
  subst v
  rfl

theorem degree_gate_daughter_map (t : Offer) (r : Edge) (A : List DegreeGateWordOffer) :
    (degreeGateDaughterSchedule t r A).map (degreeGatePrependCandidate [(t,r)]) =
      A.filter (fun q=>decide (List.IsPrefix [(t,r)] q.1)) := by
  unfold degreeGateDaughterSchedule
  rw [List.map_map]
  conv_rhs => rw [←List.map_id (A.filter _)]
  apply List.map_congr_left
  intro q hq
  exact degree_gate_prepend_drop t r q (of_decide_eq_true (List.mem_filter.mp hq).2)

theorem degree_gate_daughter_mem (t : Offer) (r : Edge) (A : List DegreeGateWordOffer)
    (z : DegreeGateWordOffer) :
    z∈degreeGateDaughterSchedule t r A ↔ degreeGatePrependCandidate [(t,r)] z∈A := by
  constructor
  · intro hz
    have hh := List.mem_map_of_mem (f := degreeGatePrependCandidate [(t,r)]) hz
    rw [degree_gate_daughter_map] at hh
    exact (List.mem_filter.mp hh).1
  · intro hz
    have hh : degreeGatePrependCandidate [(t,r)] z∈
        A.filter (fun q=>decide (List.IsPrefix [(t,r)] q.1)) :=
      List.mem_filter.mpr ⟨hz,decide_eq_true (List.prefix_append _ _)⟩
    rw [←degree_gate_daughter_map] at hh
    obtain ⟨q,hq,hEq⟩ := List.mem_map.mp hh
    have hv : q=z := by
      obtain ⟨a,b⟩ := q
      obtain ⟨c,d⟩ := z
      change ((t,r)::a,b)=((t,r)::c,d) at hEq
      cases hEq
      rfl
    exact hv ▸ hq

theorem degree_gate_daughter_nodup (t : Offer) (r : Edge) (A : List DegreeGateWordOffer)
    (hA : A.Nodup) : (degreeGateDaughterSchedule t r A).Nodup := by
  have H := hA.filter (fun q=>decide (List.IsPrefix [(t,r)] q.1))
  rw [←degree_gate_daughter_map] at H
  exact List.Nodup.of_map _ H

theorem degree_gate_daughter_order (t : Offer) (r : Edge) (A : List DegreeGateWordOffer)
    (clock : DegreeGateWordOffer→ℝ) (hA : A.Pairwise (fun a b=>clock a≤clock b)) :
    (degreeGateDaughterSchedule t r A).Pairwise
      (fun a b=>clock (degreeGatePrependCandidate [(t,r)] a)≤clock (degreeGatePrependCandidate [(t,r)] b)) := by
  have H := hA.filter (fun q=>decide (List.IsPrefix [(t,r)] q.1))
  rwa [←degree_gate_daughter_map,List.pairwise_map] at H

theorem degree_gate_logical_daughter_survival (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (t : Offer) (r : Edge) (ht : t∈degreeGateFirstOffers T e p) (hr : r∈degreeGateFirstChildren e t)
    (A : List DegreeGateWordOffer) :
    degreeGateWordChild e t r A (degreeGateDirectResources T (d+1) e p) ↔
      []∈degreeGateWordScan r (degreeGateDaughterSchedule t r A) (degreeGateDirectResources T d r (some t)) := by
  unfold degreeGateWordChild
  dsimp only
  rw [degree_gate_direct_child_resource_roster T d e p t r ht hr]
  rw [←degree_gate_daughter_map]
  exact degree_gate_child_prepend_survival e [(t,r)] _ _
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

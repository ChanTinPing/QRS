module

public import CriticalQueryTrueResidualForestActualRosterERChart
public import CriticalQueryTrueResidualForestActualCanonicalPairAddresses
public import CriticalQueryTrueResidualForestActualBernoulliEvent
public import CriticalQueryTrueResidualForestActualCanonicalBad
public import CriticalQueryReferenceFIFORowReadout
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Reference Poissonization
open scoped Classical
noncomputable section
variable {W : Type*} [LinearOrder W]

local instance (U : Finset W) : DecidableEq ↥U := LinearOrder.toDecidableEq

set_option maxHeartbeats 1800000 in
theorem forest_roster_reference_acyclic_event (U : Finset W)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) (B : Finset (↥U×↥U)→Prop) :
    let P := bitField (E:=↥(U.powersetCard 2)) q hq.le hq1.le
    let A := fun y=>(forestRosterBitGraph U y).IsAcyclic
    eventProb P (fun y=>A y ∧ B (forestRosterDirected U y))/eventProb P A =
      ∑ s : CanonicalForestState ↥U, if B (forestCanonicalDirected s) then
        (edgeProductConditionedLaw (forestGraphicFeasible forestCanonicalLeft forestCanonicalRight)
          (forest_graphic_empty _ _) q hq hq1).mass s else 0 := by
  classical
  dsimp only
  let e := forestTwoSubsetOrderedPair U
  let a := @forestCanonicalLeft ↥U _
  let b := @forestCanonicalRight ↥U _
  let F := forestGraphicFeasible a b
  let P := bitField (E:=↥(U.powersetCard 2)) q hq.le hq1.le
  let Q := bitField (E:=ForestCanonicalEdge ↥U) q hq.le hq1.le
  let S := fun x : ForestCanonicalEdge ↥U→Bool=>univ.filter (fun e=>x e=true)
  let D := fun x : ForestCanonicalEdge ↥U→Bool=>F (S x)
  let C := fun s : CanonicalForestState ↥U=>B (forestCanonicalDirected s)
  let N := fun x : ForestCanonicalEdge ↥U→Bool=>∃ s : CanonicalForestState ↥U,
    (∀ i,x i=decide (i∈s.val)) ∧ C s
  have hDen (y : ↥(U.powersetCard 2)→Bool) :
      (forestRosterBitGraph U y).IsAcyclic↔D (y∘e) := by
    change (forestRosterBitGraph U y).IsAcyclic↔(forestGraphicGraph a b (S (y∘e))).IsAcyclic
    rw [forest_roster_bit_graph_exact]
    rfl
  have hNum (y : ↥(U.powersetCard 2)→Bool) :
      (forestRosterBitGraph U y).IsAcyclic ∧ B (forestRosterDirected U y) ↔ N (y∘e) := by
    constructor
    · rintro ⟨hA,hB⟩
      let s : CanonicalForestState ↥U := ⟨S (y∘e),(hDen y).mp hA⟩
      refine ⟨s,?_,?_⟩
      · intro i
        change y (e i)=decide (i∈univ.filter (fun j=>y (e j)=true))
        cases hh : y (e i) <;> simp [hh]
      · unfold C forestCanonicalDirected forestRosterDirected at *
        rw [forest_roster_bit_graph_exact] at hB
        exact hB
    · rintro ⟨s,he,hB⟩
      have hs : S (y∘e)=s.val := by
        ext j
        change j∈univ.filter (fun i=>y (e i)=true)↔_
        simp [show y (e j)=decide (j∈s.val) from he j]
      refine ⟨(hDen y).mpr (by change F (S (y∘e)); rw [hs]; exact s.property),?_⟩
      unfold C forestCanonicalDirected forestRosterDirected at *
      rw [forest_roster_bit_graph_exact]
      change B (univ.filter (fun e'=>(forestGraphicGraph a b (S (y∘e))).Adj e'.1 e'.2))
      rwa [hs]
  change eventProb P _/eventProb P _=_
  have hNum' : (fun y=>(forestRosterBitGraph U y).IsAcyclic ∧ B (forestRosterDirected U y))=(fun y=>N (y∘e)) :=
    funext (fun y=>propext (hNum y))
  have hDen' : (fun y=>(forestRosterBitGraph U y).IsAcyclic)=(fun y=>D (y∘e)) :=
    funext (fun y=>propext (hDen y))
  rw [hNum',hDen',reference_bitfield_reindex e q hq.le hq1.le N,
    reference_bitfield_reindex e q hq.le hq1.le D]
  exact edge_product_conditioned_bernoulli_event F (forest_graphic_empty _ _) q hq hq1 C

#print axioms forest_roster_reference_acyclic_event
end
end JSP960.CriticalQuery.Predictable

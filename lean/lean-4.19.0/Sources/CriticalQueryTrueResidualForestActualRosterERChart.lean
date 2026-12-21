module

public import CriticalQueryTrueResidualForestActualCanonicalPairAddresses
public import CriticalQueryTrueResidualForestActualBernoulliOdds
public import CriticalQueryTrueResidualForestActualCanonicalBad
public import CriticalQueryReferenceFIFORowReadout
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Reference Poissonization
open scoped Classical
noncomputable section
variable {W : Type*} [LinearOrder W]

def forestRosterBitGraph (U : Finset W) (y : ↥(U.powersetCard 2)→Bool) : SimpleGraph ↥U :=
  (referenceRosterGraph U (nativeExtendRosterEdgeBits U y)).comap Subtype.val

theorem forest_roster_bit_graph_exact (U : Finset W) (y : ↥(U.powersetCard 2)→Bool) :
    forestRosterBitGraph U y=forestGraphicGraph forestCanonicalLeft forestCanonicalRight
      (univ.filter (fun e=>y (forestTwoSubsetOrderedPair U e)=true)) := by
  let S := univ.filter (fun e=>y (forestTwoSubsetOrderedPair U e)=true)
  symm
  have he : forestCanonicalEdgeSet (forestRosterBitGraph U y)=S := by
    ext e
    have hn : e.val.1.val≠e.val.2.val := fun h=>e.property.ne (Subtype.ext h)
    have hm : ({e.val.1.val,e.val.2.val}:Finset W)∈U.powersetCard 2 := by
      simpa only [forest_two_subset_ordered_pair_apply] using (forestTwoSubsetOrderedPair U e).property
    simp [forestCanonicalEdgeSet,forestRosterBitGraph,referenceRosterGraph,nativeExtendRosterEdgeBits,
      forestCanonicalLeft,forestCanonicalRight,S,hn,hm,(mem_powersetCard.mp hm).1,e.val.1.property,e.val.2.property]
    congr 1
  change forestGraphicGraph forestCanonicalLeft forestCanonicalRight S=forestRosterBitGraph U y
  rw [←he,forest_canonical_graph_edgeSet]

def forestRosterDirected (U : Finset W) (y : ↥(U.powersetCard 2)→Bool) :
    Finset (↥U×↥U) := univ.filter (fun e=>(forestRosterBitGraph U y).Adj e.1 e.2)


#print axioms forest_roster_bit_graph_exact
end
end JSP960.CriticalQuery.Predictable

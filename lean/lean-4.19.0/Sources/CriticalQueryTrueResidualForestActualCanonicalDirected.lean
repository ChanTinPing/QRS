module

public import CriticalQueryTrueResidualForestActualCanonicalLabel
public import CriticalQueryTrueResidualForestActualTVConversions
public import CriticalQueryActualLateNativeForestSplice
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Poissonization
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] [Fintype V]

def forestCanonicalDirected (x : FeasibleEdgeState (ForestCanonicalEdge V)
    (forestGraphicFeasible forestCanonicalLeft forestCanonicalRight)) : Finset (V×V) :=
  univ.filter fun e=>(forestGraphicGraph forestCanonicalLeft forestCanonicalRight x.val).Adj e.1 e.2

theorem forest_canonical_directed_decode {X : Type*} (R : Finset X) (G : SimpleGraph X)
    (f : ForestPhysicalRetained R G (fun A : SimpleGraph V=>A.IsAcyclic)) :
    forestCanonicalDirected (forestCanonicalRetainedDecode R G f)=
      univ.filter (fun e : V×V=>G.Adj (f.val e.1) (f.val e.2)) := by
  unfold forestCanonicalDirected
  have he : forestGraphicGraph forestCanonicalLeft forestCanonicalRight
      (forestCanonicalRetainedDecode R G f).val=G.comap f.val := forest_canonical_graph_edgeSet _
  rw [he]
  ext q
  simp only [mem_filter,mem_univ,true_and,comap_adj]

theorem forest_directed_halfMassL1_of_event (P Q : FiniteLaw (FeasibleEdgeState (ForestCanonicalEdge V)
    (forestGraphicFeasible forestCanonicalLeft forestCanonicalRight))) (ε : ℝ)
    (h : EventTVBound P.mass Q.mass ε) :
    halfMassL1 (mapLaw P forestCanonicalDirected) (mapLaw Q forestCanonicalDirected)≤ε :=
  (halfMassL1_mapLaw_contraction P Q forestCanonicalDirected).trans (halfMassL1_le_of_eventTV P Q ε h)

#print axioms forest_canonical_directed_decode
end
end JSP960.CriticalQuery.Predictable

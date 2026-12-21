module

public import BookPrivateCavitySameMStaticTrueDegreeGateRootStrike
public import BookPrivateCavitySameMStaticTrueDegreeGateReducedGenerator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateEdgeUnion (A : List Offer) : Finset Edge :=
  A.foldr (fun t W=>t.edges.toFinset∪W) ∅

theorem degree_gate_mem_edge_union (A : List Offer) (e : Edge) :
    e∈degreeGateEdgeUnion A ↔ ∃ t∈A,e∈t.edges := by
  induction A with
  | nil => simp [degreeGateEdgeUnion]
  | cons t A ih =>
    change e∈t.edges.toFinset∪degreeGateEdgeUnion A ↔ _
    simp [ih,or_and_right]; aesop

/-- Simultaneous zero-time hits commute exactly: pairwise edge-disjoint
offers survive to be accepted in any initial order. -/
theorem degree_gate_zero_strikes_exact (A : List Offer) (G : Finset Edge)
    (hD : A.Pairwise fun t q=>Disjoint t.edges.toFinset q.edges.toFinset)
    (hL : ∀ t∈A,t.edges.toFinset⊆G) :
    degreeGateSetScan (fun _=>true) A G=G\degreeGateEdgeUnion A := by
  induction A generalizing G with
  | nil => simp [degreeGateSetScan,degreeGateEdgeUnion]
  | cons t A ih =>
    have hT : t.edges.toFinset⊆G := hL t (by simp)
    have hDA := List.pairwise_cons.mp hD
    have hLA (q : Offer) (hq : q∈A) : q.edges.toFinset⊆G\t.edges.toFinset := by
      intro e he
      exact mem_sdiff.mpr ⟨hL q (by simp [hq]) he,fun h=>disjoint_left.mp (hDA.1 q hq) h he⟩
    change degreeGateSetScan (fun _=>true) A (degreeGateSetStep (fun _=>true) G t) =
      G\(t.edges.toFinset∪degreeGateEdgeUnion A)
    rw [degreeGateSetStep,if_pos ⟨rfl,hT⟩,ih _ hDA.2 hLA]
    ext e
    simp [mem_sdiff,not_or,and_assoc]

theorem degree_gate_zero_then_positive (A P : List Offer) (G : Finset Edge)
    (hD : A.Pairwise fun t q=>Disjoint t.edges.toFinset q.edges.toFinset)
    (hL : ∀ t∈A,t.edges.toFinset⊆G) :
    degreeGateSetScan (fun _=>true) (A++P) G =
      degreeGateSetScan (fun _=>true) P (G\degreeGateEdgeUnion A) := by
  unfold degreeGateSetScan
  rw [List.foldl_append]
  change degreeGateSetScan (fun _=>true) P (degreeGateSetScan (fun _=>true) A G)=_
  rw [degree_gate_zero_strikes_exact A G hD hL]
  rfl

theorem degree_gate_prune_is_zero_initial (G : Graph) (A : List Offer)
    (hD : A.Pairwise fun t q=>Disjoint t.edges.toFinset q.edges.toFinset)
    (hL : ∀ t∈A,Eligible G t) :
    degreeGateSetScan (fun _=>true) A G.toFinset=(degreeGateFiltered G A.toFinset).toFinset := by
  rw [degree_gate_zero_strikes_exact A G.toFinset hD (fun t ht=>(degree_gate_set_eligible G t).mpr (hL t ht))]
  ext e
  simp [degreeGateFiltered,degree_gate_mem_edge_union,not_exists,not_and_or,or_iff_not_imp_left]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

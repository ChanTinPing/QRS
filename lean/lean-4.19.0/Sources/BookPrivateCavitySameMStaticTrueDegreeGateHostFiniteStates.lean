module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualCal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGateBoundedHostGraphs (N : ℕ) : Finset Graph :=
  let E := physicalCompleteEdges N
  (range (E.card+1)).biUnion fun j =>
    (univ : Finset (Fin j → ↥E)).image fun f => List.ofFn (fun i=>(f i).val)

theorem degree_gate_bounded_host_graph_mem (N i : ℕ) (G : Graph) (hG : CompleteAcceptedAt N i G) :
    G ∈ degreeGateBoundedHostGraphs N := by
  let E := physicalCompleteEdges N
  have hGeo := complete_accepted_geometry hG
  have hSub : G.toFinset⊆E := by
    intro e he
    exact mem_physicalCompleteEdges.mpr (hGeo.2.2 e (List.mem_toFinset.mp he))
  have hLen : G.length≤E.card := by
    rw [←List.toFinset_card_of_nodup hGeo.1]
    exact Finset.card_le_card hSub
  let f (i : Fin G.length) : ↥E := ⟨G[i.val],hSub (List.mem_toFinset.mpr (List.getElem_mem i.isLt))⟩
  refine mem_biUnion.mpr ⟨G.length,mem_range.mpr (Nat.lt_succ_of_le hLen),mem_image.mpr ⟨f,mem_univ _,?_⟩⟩
  exact List.ofFn_getElem

theorem degree_gate_common_finite_row_depth (N i : ℕ) (a : ℝ)
    (b : ℝ≥0∞) [Fact (b≤1)] (h H : ℝ)
    (hEach : ∀ G,t4ActualGood N a i G → ∃ q,DegreeGatePhysicalRowCal N q G b h H) :
    ∃ q, ∀ G,t4ActualGood N a i G → DegreeGatePhysicalRowCal N q G b h H := by
  let X := (degreeGateBoundedHostGraphs N).filter (t4ActualGood N a i)
  let depth (G : Graph) := if hg : t4ActualGood N a i G then (hEach G hg).choose else 0
  refine ⟨X.sup depth,?_⟩
  intro G hg t ht j hj r Z hZ u hu
  have hIn : G∈X := mem_filter.mpr ⟨degree_gate_bounded_host_graph_mem N i G hg.1.1.2.1,hg⟩
  have hLe : depth G≤j := (Finset.le_sup (f:=depth) hIn).trans hj
  have hQ : (hEach G hg).choose≤j := by simpa only [depth,dite_eq_left hg] using hLe
  exact (hEach G hg).choose_spec t ht j hQ r Z hZ u hu

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

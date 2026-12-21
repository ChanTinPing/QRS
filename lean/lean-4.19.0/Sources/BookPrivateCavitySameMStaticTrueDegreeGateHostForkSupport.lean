module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_fork_trace_exact_support (e : ℕ×ℕ) (V W : DegreeGateWord) (k : ℕ)
    (h : ∀ i<k,DegreeGateSharedIndex V W i) :
    degreeGateRealTraceEdges (degreeGatePhysicalForkMergedTrace e V W k) =
      degreeGateRealTraceEdges (degreeGateRealWordTrace e V) ∪
      degreeGateRealTraceEdges (degreeGateRealWordTrace e W) := by
  let X := degreeGateRealWordTrace e V
  let Y := degreeGateRealWordTrace e W
  have hs : (Y.take k).toFinset ⊆ X.toFinset := by
    intro z hz
    obtain ⟨i,hi⟩ := List.getElem?_of_mem (List.mem_toFinset.mp hz)
    have hiK : i<k := ((List.getElem?_eq_some_iff.mp hi).choose).trans_le
      (by simp)
    rw [List.getElem?_take_of_lt hiK] at hi
    have H := degree_gate_oriented_shared_birth e V W i (h i hiK)
    change X[i]?=Y[i]? at H
    exact List.mem_toFinset.mpr (List.mem_of_getElem? (H.trans hi))
  have ht : degreeGateRealTraceEdges (Y.take k)⊆degreeGateRealTraceEdges X := by
    intro z hz
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨a,hs ha,he⟩
  change degreeGateRealTraceEdges (X++Y.drop k)=_
  rw [degree_gate_real_trace_edges_append]
  change degreeGateRealTraceEdges X ∪ degreeGateRealTraceEdges (Y.drop k) =
    degreeGateRealTraceEdges X ∪ degreeGateRealTraceEdges Y
  conv_rhs => rw [←List.take_append_drop k Y,degree_gate_real_trace_edges_append,←Finset.union_assoc,Finset.union_eq_left.mpr ht]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartMergedSet
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_chart_share_ancestor_at (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (i : ℕ)
    (hi : DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i) :
    (degreeGateAncestralBirths C hs e he)[i]?=(degreeGateAncestralBirths C hs f hf)[i]? := by
  obtain ⟨hE,hF,hEq⟩ := hi
  let A := degreeGateAncestralBirths C hs e he
  let B := degreeGateAncestralBirths C hs f hf
  have heA : i<A.length := degree_gate_chart_word_length C hs (C.roster.image C.physical)
    (fun t ht=>mem_image_of_mem _ ht) e he ▸ hE
  have hfB : i<B.length := degree_gate_chart_word_length C hs (C.roster.image C.physical)
    (fun t ht=>mem_image_of_mem _ ht) f hf ▸ hF
  have H := degree_gate_chart_ancestor_index C hs e he ⟨i,heA⟩
  have H' := degree_gate_chart_ancestor_index C hs f hf ⟨i,hfB⟩
  have hEA : A[i]∈C.roster := (degree_gate_ancestral_births_geom C hs e he).1
    (List.mem_toFinset.mpr (List.getElem_mem heA))
  have hFB : B[i]∈C.roster := (degree_gate_ancestral_births_geom C hs f hf).1
    (List.mem_toFinset.mpr (List.getElem_mem hfB))
  have hAB : A[i]=B[i] := degree_gate_candidate_code_inj C hs hEA hFB (H.trans (hEq.trans H'.symm))
  change A[i]?=B[i]?
  rw [List.getElem?_eq_getElem heA,List.getElem?_eq_getElem hfB,hAB]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

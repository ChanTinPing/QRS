module

public import TrueFourCycleIndependentOffShortActualGraftFootprint
public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartMergedSet
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Canonical support cardinal counts the shared last birth once even
when it leads to different child resources in the two arms. -/
theorem off_native_pair_formal_vertices_card
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : degreeGateUniqueBirthTop C) (T : Finset Offer)
    (hTyped : degreeGateTyped C T)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (k : ℕ) :
    let W := degreeGateResourceAddress C hs e he
    let V := degreeGateResourceAddress C hs f hf
    let L := degreeGateAncestralBirths C hs e he
    let R := degreeGateAncestralBirths C hs f hf
    let X := L.toFinset∪R.toFinset
    (∀ i,DegreeGateSharedIndex W V i ↔ i<k) →
    (degreeGateEdgeVertices (degreeGatePositiveSupport X)).card=2+W.length+(V.length-k) := by
  intro W V L R X hCut
  have hL := degree_gate_ancestral_births_geom C hs e he
  have hR := degree_gate_ancestral_births_geom C hs f hf
  have hX : X⊆C.roster := Finset.union_subset hL.1 hR.1
  have hAnc : DegreeGateAncestral X := by
    intro t ht
    rw [degree_gate_union_positive_support]
    exact (Finset.mem_union.mp ht).elim
      (fun h=>Finset.mem_union_left _ (hL.2.1 _ h))
      (fun h=>Finset.mem_union_right _ (hR.2.1 _ h))
  have hND := degree_gate_chart_merged_ancestry_nodup C hs e f he hf k
    (fun i hi=>(hCut i).mp hi)
  have hMerge := degree_gate_chart_merged_toFinset C hs e f he hf k (fun i hi=>(hCut i).mpr hi)
  change (L ++ R.drop k).toFinset = X at hMerge
  have hLW : L.length = W.length := (degree_gate_chart_word_length C hs T hTyped e he).symm
  have hRV : R.length = V.length := (degree_gate_chart_word_length C hs T hTyped f hf).symm
  rw [degree_gate_ancestor_vertices_card C hUnique X hX hAnc,←hMerge,List.toFinset_card_of_nodup hND,
    List.length_append,List.length_drop,hLW,hRV,Nat.add_assoc]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

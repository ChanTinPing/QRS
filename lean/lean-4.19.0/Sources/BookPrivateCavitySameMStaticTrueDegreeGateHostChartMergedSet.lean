module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartMerged
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_ancestral_vertices_eq (X : Finset Offer) (H : DegreeGateAncestral X) :
    degreeGateEdgeVertices (degreeGatePositiveSupport X) = insert 0 (insert 1 (X.image Offer.c)) := by
  ext x
  rw [degree_gate_positive_support_vertices_mem]
  simp only [mem_insert]
  constructor
  · rintro (h|h|⟨q,hq,hA|hB|hC⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact hA.symm ▸ (degree_gate_ancestor_birth_vertices X H q hq).1
    · exact hB.symm ▸ (degree_gate_ancestor_birth_vertices X H q hq).2
    · exact Or.inr (Or.inr (mem_image.mpr ⟨q,hq,hC.symm⟩))
  · rintro (h|h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨q,hq,hqv⟩ := mem_image.mp h
      exact Or.inr (Or.inr ⟨q,hq,Or.inr (Or.inr hqv.symm)⟩)

theorem degree_gate_chart_merged_toFinset (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (k : ℕ)
    (hk : ∀ i<k,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i) :
    (degreeGateAncestralBirths C hs e he++(degreeGateAncestralBirths C hs f hf).drop k).toFinset =
      (degreeGateAncestralBirths C hs e he).toFinset ∪ (degreeGateAncestralBirths C hs f hf).toFinset := by
  let X := degreeGateAncestralBirths C hs e he
  let Y := degreeGateAncestralBirths C hs f hf
  have hX := degree_gate_chart_word_length C hs (C.roster.image C.physical) (fun t h=>mem_image_of_mem _ h) e he
  have hY := degree_gate_chart_word_length C hs (C.roster.image C.physical) (fun t h=>mem_image_of_mem _ h) f hf
  have hSub : (Y.take k).toFinset⊆X.toFinset := by
    intro t ht
    obtain ⟨i,hi⟩ := List.getElem?_of_mem (List.mem_toFinset.mp ht)
    have hik : i<k := ((List.getElem?_eq_some_iff.mp hi).choose).trans_le (by simp)
    rw [List.getElem?_take_of_lt hik] at hi
    obtain ⟨hiY,heY⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hx,hy,hsEq⟩ := hk i hik
    have hiX : i<X.length := hX ▸ hx
    have hCX := degree_gate_chart_ancestor_index C hs e he ⟨i,hiX⟩
    have hCY := degree_gate_chart_ancestor_index C hs f hf ⟨i,hiY⟩
    change degreeGateCandidateCode C hs X[i] = _ at hCX
    change degreeGateCandidateCode C hs Y[i] = _ at hCY
    rw [heY] at hCY
    have hMt : X[i]∈X := List.getElem_mem hiX
    have hTt : t∈Y := List.mem_of_getElem? hi
    exact List.mem_toFinset.mpr (degree_gate_candidate_code_inj C hs
      ((degree_gate_ancestral_births_geom C hs e he).1 (List.mem_toFinset.mpr hMt))
      ((degree_gate_ancestral_births_geom C hs f hf).1 (List.mem_toFinset.mpr hTt))
      (hCX.trans (hsEq.trans hCY.symm)) ▸ hMt)
  change (X++Y.drop k).toFinset=X.toFinset∪Y.toFinset
  rw [List.toFinset_append]
  conv_rhs => rw [←List.take_append_drop k Y,List.toFinset_append,←Finset.union_assoc,Finset.union_eq_left.mpr hSub]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

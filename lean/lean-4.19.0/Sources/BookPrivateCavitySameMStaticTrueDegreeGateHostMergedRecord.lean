module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartRecord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_chart_merged_record (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (k i : ℕ) :
    let A := degreeGateAncestralBirths C hs e he
    let B := degreeGateAncestralBirths C hs f hf
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let Z := degreeGatePhysicalForkMergedTrace (C.φ 0,C.φ 1) V W k
    ∀ (q : Offer), (A++B.drop k)[i]?=some q →
      ∃ z, Z[i]?=some z ∧ z.2=C.φ q.c ∧
        ({canonicalEdge z.1.1 z.2,canonicalEdge z.1.2 z.2} : Finset Edge)=
          (degreeGateSpokes q).image (degreeGatePaintEdge C.φ) := by
  intro A B V W Z q hQ
  let root := (C.φ 0,C.φ 1)
  have hLen (e : Edge) (he : e∈C.graph) :
      (degreeGateRealWordTrace root (degreeGateResourceAddress C hs e he)).length =
        (degreeGateAncestralBirths C hs e he).length := by
    simp [degreeGateRealWordTrace,degree_gate_oriented_trace_length,
      degree_gate_chart_word_length C hs T hT e he]
  have hX := hLen e he
  have hY := hLen f hf
  let X := degreeGateRealWordTrace root V
  let Y := degreeGateRealWordTrace root W
  by_cases hi : i<A.length
  · rw [List.getElem?_append_left hi] at hQ
    obtain ⟨_,hA⟩ := List.getElem?_eq_some_iff.mp hQ
    have hi' : i<X.length := hX.symm ▸ hi
    let z := X[i]
    have hZ : Z[i]?=some z := by
      change (X++Y.drop k)[i]?=some z
      rw [List.getElem?_append_left hi',List.getElem?_eq_getElem hi']
    have H := degree_gate_chart_spoke_at C hs T hT e he ⟨i,hi⟩
    change let r := X[i]?.getD ((0,0),0); r.2=C.φ A[i].c ∧ _ at H
    rw [hA,List.getElem?_eq_getElem hi'] at H
    exact ⟨z,hZ,H⟩
  · have hiA : A.length ≤ i := le_of_not_gt hi
    rw [List.getElem?_append_right hiA,List.getElem?_drop] at hQ
    let j := k+(i-A.length)
    change B[j]?=some q at hQ
    obtain ⟨hj,hB⟩ := List.getElem?_eq_some_iff.mp hQ
    have hj' : j<Y.length := hY.symm ▸ hj
    have hiX : X.length ≤ i := hX.symm ▸ hiA
    let z := Y[j]
    have hZ : Z[i]?=some z := by
      change (X++Y.drop k)[i]?=some z
      rw [List.getElem?_append_right hiX,List.getElem?_drop,hX]
      exact List.getElem?_eq_getElem hj'
    have H := degree_gate_chart_spoke_at C hs T hT f hf ⟨j,hj⟩
    change let r := Y[j]?.getD ((0,0),0); r.2=C.φ B[j].c ∧ _ at H
    rw [hB,List.getElem?_eq_getElem hj'] at H
    exact ⟨z,hZ,H⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

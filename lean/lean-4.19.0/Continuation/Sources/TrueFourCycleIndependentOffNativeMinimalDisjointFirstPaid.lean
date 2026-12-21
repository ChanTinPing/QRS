module

public import TrueFourCycleIndependentOffNativeMinimalDisjointEndpoints
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatPrefix
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The paid first repeat is itself the cross-endpoint match in a
minimal disjoint sector. This uses the actual chronological old
prefix, not an assumed left-before-right birth chronology. -/
theorem off_native_minimal_first_paid_chord_and_cross_alias
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hTop : degreeGateUniqueBirthTop C) (hTriangles : degreeGateTrianglesAreBirths C)
    (hRoot : C.φ 0≠C.φ 1)
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDistinct : m≠n) (hType : C.physical m=C.physical n) (E F : Finset ℕ) :
    let A := degreeGateAncestralBirths C hs (degreeGateBirthParent m) (C.live m hm).1
    let B := degreeGateAncestralBirths C hs (degreeGateBirthParent n) (C.live n hn).1
    let X := A.toFinset∪B.toFinset
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport X)
    ¬Set.InjOn C.φ ↑U → E∪F⊆U → Set.InjOn C.φ ↑E → Set.InjOn C.φ ↑F →
    U.card-(U.image C.φ).card=(E∪F).card-((E∪F).image C.φ).card →
    ∃ q∈X, ∃ x,
      let Y := degreeGatePriorBirths X q.c
      let S := degreeGatePositiveSupport Y
      let V := degreeGateEdgeVertices S
      x∈V ∧ x<q.c ∧ C.φ x=C.φ q.c ∧
      ((x∈E ∧ q.c∈F) ∨ (x∈F ∧ q.c∈E)) ∧
      Set.InjOn C.φ ↑V ∧
      ∃ z : Edge, z.1<z.2 ∧ z.1∈V ∧ z.2∈V ∧
        degreeGatePaintEdge C.φ z∈(C.physical q).edges ∧
        degreeGatePaintEdge C.φ z∉S.image (degreeGatePaintEdge C.φ) := by
  intro A B X U hRepeat hSub hE hF hLoss
  obtain ⟨q,hq,i,hi,j,hj,hAge,hInj,hOld,z,hz,hz₁,hz₂,hEdge,hExtra⟩ :=
    degree_gate_first_repeat_exact_paid_prefix C hs hTop hTriangles hRoot m n hm hn hDistinct hType hRepeat
  let Y := degreeGatePriorBirths X q.c
  let S := degreeGatePositiveSupport Y
  let V := degreeGateEdgeVertices S
  have hY : Y=(A.take i).toFinset∪(B.take j).toFinset := hAge
  have hOldV : C.φ q.c∈V.image C.φ := by simpa only [V,S,hY] using hOld
  obtain ⟨x,hx,hEq⟩ := mem_image.mp hOldV
  have hAnc : DegreeGateAncestral X := (degree_gate_two_mark_positive_ancestry C hs m n hm hn).2.1
  have hEarly : x<q.c := by
    have hx' : x∈insert 0 (insert 1 (Y.image Offer.c)) :=
      degree_gate_ancestral_vertices_eq _ (degree_gate_prior_ancestral X hAnc q.c) ▸ hx
    simp only [mem_insert] at hx'
    rcases hx' with rfl|rfl|hx'
    · have hA := q.ab; have hB := q.bc; omega
    · have hA := q.ab; have hB := q.bc; omega
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hx'
      exact (mem_filter.mp hw).2
  have hxU : x∈U := by
    obtain ⟨w,hw,hm⟩ := mem_biUnion.mp hx
    have hYsub : Y⊆X := filter_subset _ _
    exact mem_biUnion.mpr ⟨w,degree_gate_support_mono _ _ hYsub hw,hm⟩
  have hqU : q.c∈U := by
    change q.c∈degreeGateEdgeVertices (degreeGatePositiveSupport X)
    rw [degree_gate_ancestral_vertices_eq _ hAnc]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hq))
  have hCross := off_native_minimal_disjoint_alias_is_cross_endpoint C.φ E F U hSub hE hF hLoss
    x q.c hxU hqU hEarly.ne hEq
  refine ⟨q,hq,x,hx,hEarly,hEq,hCross,?_⟩
  unfold Y at hY
  rw [hY]
  exact ⟨hInj,z,hz,hz₁,hz₂,hEdge,hExtra⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartMergedSet
public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalPaidCases
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_same_vertex_count_extra_paid (C : DegreeGateCoverChart)
    (hUnique : degreeGateUniqueBirthTop C) (X : Finset Offer) (hR : X⊆C.roster)
    (hA : DegreeGateAncestral X) (e : Edge) (hE : e.1<e.2)
    (hOutside : e∉degreeGatePositiveSupport X)
    (hSame : (degreeGateEdgeVertices (insert e (degreeGatePositiveSupport X))).card=2+X.card)
    (hInj : Set.InjOn C.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X))) :
    let F := degreeGatePositiveSupport X
    let V := degreeGateEdgeVertices F
    e.1∈V ∧ e.2∈V ∧ degreeGatePaintEdge C.φ e∉F.image (degreeGatePaintEdge C.φ) := by
  intro F V
  let W := degreeGateEdgeVertices (insert e F)
  have hV : V⊆W := by
    intro x hx
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨a,mem_insert_of_mem ha,h⟩
  have hWV : V=W := eq_of_subset_of_card_le hV (by rw [show W.card=2+X.card from hSame,
    degree_gate_ancestor_vertices_card C hUnique X hR hA])
  have h1 : e.1∈V := by rw [hWV]; exact mem_biUnion.mpr ⟨e,mem_insert_self _ _,by simp⟩
  have h2 : e.2∈V := by rw [hWV]; exact mem_biUnion.mpr ⟨e,mem_insert_self _ _,by simp⟩
  refine ⟨h1,h2,?_⟩
  intro h
  have hOrd : ∀ x∈F,x.1<x.2 := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · norm_num
    · obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
      simp only [degreeGateSpokes,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact t.ab.trans t.bc
      · exact t.bc
  have he := degree_gate_paint_edge_lift F C.φ hInj hOrd e.1 e.2 h1 h2 h
  have hCan : canonicalEdge e.1 e.2=e :=
    (show (min e.1 e.2,max e.1 e.2)=e from by rw [min_eq_left hE.le,max_eq_right hE.le,Prod.eta])
  rw [hCan] at he
  exact hOutside he

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

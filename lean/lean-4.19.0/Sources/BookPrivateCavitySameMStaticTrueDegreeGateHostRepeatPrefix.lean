module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatPaidEdge
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_first_repeat_exact_paid_prefix (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hYellow : degreeGateUniqueBirthTop C) (hT : degreeGateTrianglesAreBirths C)
    (hRoot : C.φ 0≠C.φ 1)
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDistinct : m≠n) (hType : C.physical m=C.physical n) :
    let A := degreeGateAncestralBirths C hs (degreeGateBirthParent m) (C.live m hm).1
    let B := degreeGateAncestralBirths C hs (degreeGateBirthParent n) (C.live n hn).1
    let X := A.toFinset∪B.toFinset
    ¬Set.InjOn C.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)) →
    ∃ q∈X,∃ i≤A.length,∃ j≤B.length,
      let U := (A.take i).toFinset∪(B.take j).toFinset
      let F := degreeGatePositiveSupport U
      let V := degreeGateEdgeVertices F
      degreeGatePriorBirths X q.c=U ∧
      Set.InjOn C.φ ↑V ∧ C.φ q.c∈V.image C.φ ∧
      ∃ (z : Edge), z.1<z.2 ∧ z.1∈V ∧ z.2∈V ∧
        degreeGatePaintEdge C.φ z∈(C.physical q).edges ∧
        degreeGatePaintEdge C.φ z∉F.image (degreeGatePaintEdge C.φ) := by
  intro A B X hNot
  rcases degree_gate_actual_mark_pair_paid_cases C hs hYellow hT hRoot m n hm hn hDistinct hType with h|h
  · exact False.elim (hNot h.1)
  · obtain ⟨q,hq,hInj,⟨w,hw,hEq⟩,_,z,hZ,hExtra,hPaid,hSame,_⟩ := h
    let Y := degreeGatePriorBirths X q.c
    obtain ⟨i,hi,j,hj,hY⟩ := degree_gate_pair_prior_prefixes C hs m n hm hn q.c
    obtain ⟨hR,hA,_,_⟩ := degree_gate_two_mark_positive_ancestry C hs m n hm hn
    have hRY : Y⊆C.roster := (Finset.filter_subset _ _).trans hR
    have hAY : DegreeGateAncestral Y := degree_gate_prior_ancestral X hA q.c
    obtain ⟨h1,h2,hOutside⟩ := degree_gate_same_vertex_count_extra_paid C hYellow Y hRY hAY
      z hZ hExtra hSame hInj
    have hw' : C.φ q.c ∈ (degreeGateEdgeVertices (degreeGatePositiveSupport Y)).image C.φ :=
      mem_image.mpr ⟨w,hw,hEq⟩
    refine ⟨q,hq,i,hi,j,hj,hY,?_,?_,z,hZ,?_,?_,hPaid,?_⟩
    all_goals rw [←hY]
    · exact hInj
    · exact hw'
    · exact h1
    · exact h2
    · exact hOutside

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

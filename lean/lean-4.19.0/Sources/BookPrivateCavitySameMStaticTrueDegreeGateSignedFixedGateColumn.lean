module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedGateTotal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- A nonspecial resource belongs to at most three triangles touched
by a fixed gate.  The pivot-specific incidence count costs at most
three versions of each such triangle. -/
theorem degree_gate_fixed_gate_nonspecial_triangle_count (T : Finset Offer)
    (τ : Offer) (i : Edge) (hi : i∉τ.edges) :
    (T.filter (fun q=>i∈q.edges ∧ ∃ j∈τ.edges,j∈q.edges)).card≤3 := by
  let F := T.filter (fun q=>i∈q.edges ∧ ∃ j∈τ.edges,j∈q.edges)
  have hChoose (q : {q // q∈F}) : ∃ j∈τ.edges,j∈q.1.edges := (mem_filter.mp q.2).2.2
  let key (q : {q // q∈F}) : {j // j∈τ.edges.toFinset} :=
    ⟨(hChoose q).choose,List.mem_toFinset.mpr (hChoose q).choose_spec.1⟩
  have hInj : Function.Injective key := by
    intro q q' heq
    have hd := congrArg Subtype.val heq
    change (hChoose q).choose=(hChoose q').choose at hd
    have hL := (hChoose q).choose_spec
    have hR := (hChoose q').choose_spec
    have hii : i≠(hChoose q).choose := fun h=>hi (h ▸ hL.1)
    apply Subtype.ext
    exact offer_eq_of_two_edges hii (mem_faceEdges.mpr (mem_filter.mp q.2).2.1) (mem_faceEdges.mpr hL.2)
      (mem_faceEdges.mpr (mem_filter.mp q'.2).2.1) (mem_faceEdges.mpr (hd.symm ▸ hR.2))
  have hcard := Fintype.card_le_of_injective key hInj
  rw [Fintype.card_coe,Fintype.card_coe,degree_gate_offer_card] at hcard
  exact hcard

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

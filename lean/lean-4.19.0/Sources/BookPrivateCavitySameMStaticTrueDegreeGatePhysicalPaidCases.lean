module

public import BookPrivateCavitySameMStaticTrueDegreeGatePriorRepeat
public import BookPrivateCavitySameMStaticTrueDegreeGateRepeatCard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Every pair of distinct real same-type marks supplies precisely the
two cases for the h-saving curvature witness. Either the positive support
is injective and there is only one common physical type, or the first
repeat pays for its type multiplicity by a fixed old-label birth. -/
theorem degree_gate_actual_mark_pair_paid_cases (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (hUnique : degreeGateUniqueBirthTop s)
    (hT : degreeGateTrianglesAreBirths s) (hRoot : s.φ 0≠s.φ 1)
    (t u : Offer) (ht : t∈s.roster) (hu : u∈s.roster)
    (hne : t≠u) (hType : s.physical t=s.physical u) :
    let Lt := degreeGateAncestralBirths s hs (degreeGateBirthParent t) (s.live t ht).1
    let Lu := degreeGateAncestralBirths s hs (degreeGateBirthParent u) (s.live u hu).1
    let X := Lt.toFinset∪Lu.toFinset
    let F := degreeGatePositiveSupport X
    let A := degreeGatePaintEdge s.φ
    (Set.InjOn s.φ ↑(degreeGateEdgeVertices F) ∧
      A (degreeGateBirthParent t)≠A (degreeGateBirthParent u) ∧
      (∀ R : Finset Offer,
        (R.filter fun q=>A (degreeGateBirthParent t)∈q.edges ∧ A (degreeGateBirthParent u)∈q.edges).card≤1) ∧
      ∃ e∈(s.physical t).edges,e∉F.image A) ∨
    (∃ q∈X,
      let Y := degreeGatePriorBirths X q.c
      let V := degreeGateEdgeVertices (degreeGatePositiveSupport Y)
      Set.InjOn s.φ ↑V ∧
      (∃ z∈V,s.φ z=s.φ q.c) ∧
      (s.roster.filter fun w=>degreeGateBirthParent w=degreeGateBirthParent q ∧ s.φ w.c∈V.image s.φ).card
        ≤V.card ∧
      ∃ e : Edge,e.1<e.2 ∧ e∉degreeGatePositiveSupport Y ∧
        A e∈(s.physical q).edges ∧
        (degreeGateEdgeVertices (insert e (degreeGatePositiveSupport Y))).card=2+Y.card ∧
        (insert e (degreeGatePositiveSupport Y)).card=2+2*Y.card) := by
  intro Lt Lu X F A
  obtain ⟨hX,hAnc,hFt,hFu⟩ := degree_gate_two_mark_positive_ancestry s hs t u ht hu
  have hEt : degreeGateBirthParent t∈t.edges := by simp [degreeGateBirthParent,Offer.edges]
  have hEu : degreeGateBirthParent u∈u.edges := by simp [degreeGateBirthParent,Offer.edges]
  by_cases hInj : Set.InjOn s.φ ↑(degreeGateEdgeVertices F)
  · apply Or.inl
    have hNe : A (degreeGateBirthParent t)≠A (degreeGateBirthParent u) := fun h=>
      degree_gate_equal_physical_two_foci_force_collision s hs X hX t u ht hu hne hType
        _ _ hEt hEu hFt hFu h hInj
    refine ⟨hInj,hNe,fun R=>degree_gate_two_distinct_focus_type_card R _ _ hNe,?_⟩
    exact degree_gate_injective_mark_requires_extra_edge s hs hT X hX hInj
      t u (s.physical t) ht hu hne rfl hType.symm _ _ hEt hEu hFt hFu
  · apply Or.inr
    obtain ⟨q,hq,hQi,⟨z,hz,hZ⟩⟩ := degree_gate_min_paid_repeat s X hAnc hRoot hInj
    let Y := degreeGatePriorBirths X q.c
    let V := degreeGateEdgeVertices (degreeGatePositiveSupport Y)
    refine ⟨q,hq,hQi,⟨z,hz,hZ⟩,
      (degree_gate_repeated_birth_card s (degreeGateBirthParent q) (V.image s.φ)).trans (card_image_le),?_⟩
    exact degree_gate_first_repeat_extra_chord s hs hUnique hT Y ((filter_subset _ _).trans hX)
      (degree_gate_prior_ancestral X hAnc q.c) hQi q (hX hq)
      (fun h=>(lt_irrefl _ (mem_filter.mp h).2))
      (degree_gate_prior_parent_mem X hAnc q hq) z hz hZ

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

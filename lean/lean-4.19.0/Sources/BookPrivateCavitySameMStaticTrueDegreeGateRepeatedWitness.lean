module

public import BookPrivateCavitySameMStaticTrueDegreeGatePaidRepeatExists
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_parent_endpoints (X : Finset Offer) (q : Offer)
    (h : degreeGateBirthParent q∈degreeGatePositiveSupport X) :
    q.a∈degreeGateEdgeVertices (degreeGatePositiveSupport X) ∧
      q.b∈degreeGateEdgeVertices (degreeGatePositiveSupport X) := by
  exact ⟨mem_biUnion.mpr ⟨degreeGateBirthParent q,h,by simp [degreeGateBirthParent]⟩,
    mem_biUnion.mpr ⟨degreeGateBirthParent q,h,by simp [degreeGateBirthParent]⟩⟩

theorem degree_gate_canonical_extra_vertices (F : Finset Edge)
    (r q : ℕ) (hr : r∈degreeGateEdgeVertices F) (hq : q∈degreeGateEdgeVertices F) :
    degreeGateEdgeVertices (insert (canonicalEdge r q) F)=degreeGateEdgeVertices F := by
  unfold degreeGateEdgeVertices
  rw [biUnion_insert]
  apply union_eq_right.mpr
  intro x hx
  have h : x=min r q ∨ x=max r q := by simpa [canonicalEdge] using hx
  by_cases hRq : r≤q
  · rcases h with h|h
    · rw [min_eq_left hRq] at h; exact h.symm ▸ hr
    · rw [max_eq_right hRq] at h; exact h.symm ▸ hq
  · have hQr := le_of_not_ge hRq
    rcases h with h|h
    · rw [min_eq_right hQr] at h; exact h.symm ▸ hq
    · rw [max_eq_left hQr] at h; exact h.symm ▸ hr

/-- The first charged repeat supplies a real extra chord on the prior,
injectively labelled ancestral graph. Its physical new label is fixed
by the selected old vertex; this certifies the combinatorial saving and
keeps the witness at exactly one extra edge. -/
theorem degree_gate_first_repeat_extra_chord (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (hUnique : degreeGateUniqueBirthTop s)
    (hT : degreeGateTrianglesAreBirths s)
    (X : Finset Offer) (hX : X⊆s.roster) (hA : DegreeGateAncestral X)
    (hInj : Set.InjOn s.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)))
    (t : Offer) (ht : t∈s.roster) (hOld : t∉X)
    (hParent : degreeGateBirthParent t∈degreeGatePositiveSupport X)
    (z : ℕ) (hz : z∈degreeGateEdgeVertices (degreeGatePositiveSupport X))
    (hZ : s.φ z=s.φ t.c) :
    let F := degreeGatePositiveSupport X
    ∃ e : Edge,
      e.1<e.2 ∧ e∉F ∧ degreeGatePaintEdge s.φ e∈(s.physical t).edges ∧
      (degreeGateEdgeVertices (insert e F)).card=2+X.card ∧ (insert e F).card=2+2*X.card := by
  intro F
  have hRoot := degree_gate_parent_endpoints X t hParent
  have hSpoke := degree_gate_first_repeat_new_spoke s hs hT X hX hInj t ht hOld hParent
  have hCert (x : ℕ) (hx : x∈degreeGateEdgeVertices F) (hXsp : (x,t.c)∈t.edges)
      (hNew : degreeGatePaintEdge s.φ (x,t.c)∉F.image (degreeGatePaintEdge s.φ)) :
      ∃ e : Edge,
        e.1<e.2 ∧ e∉F ∧ degreeGatePaintEdge s.φ e∈(s.physical t).edges ∧
        (degreeGateEdgeVertices (insert e F)).card=2+X.card ∧ (insert e F).card=2+2*X.card := by
    let e := canonicalEdge x z
    have hNo : x≠z := by
      intro he
      subst x
      exact degree_gate_incidence_labels_distinct s t ht (z,t.c) hXsp hZ
    have hO : e.1<e.2 := by
      rcases lt_or_gt_of_ne hNo with h|h
      · simp [e,canonicalEdge,min_eq_left h.le,max_eq_right h.le,h]
      · simp [e,canonicalEdge,min_eq_right h.le,max_eq_left h.le,h]
    have hEQ : degreeGatePaintEdge s.φ e=degreeGatePaintEdge s.φ (x,t.c) := by
      change canonicalEdge (s.φ (min x z)) (s.φ (max x z))=canonicalEdge (s.φ x) (s.φ t.c)
      rcases lt_or_gt_of_ne hNo with h|h
      · rw [min_eq_left h.le,max_eq_right h.le,hZ]
      · rw [min_eq_right h.le,max_eq_left h.le,hZ]
        exact Prod.ext (min_comm _ _) (max_comm _ _)
    have hE : e∉F := fun he=>hNew (hEQ ▸ mem_image_of_mem (degreeGatePaintEdge s.φ) he)
    have hType : degreeGatePaintEdge s.φ e∈(s.physical t).edges := by
      apply List.mem_toFinset.mp
      rw [hEQ,←s.label t ht]
      exact mem_image_of_mem _ (List.mem_toFinset.mpr hXsp)
    refine ⟨e,hO,hE,hType,?_,?_⟩
    · rw [degree_gate_canonical_extra_vertices F x z hx hz]
      exact degree_gate_ancestor_vertices_card s hUnique X hX hA
    · rw [card_insert_of_not_mem hE,degree_gate_positive_support_card s hUnique X hX]
      omega
  rcases hSpoke with hL|hR
  · exact hCert t.a hRoot.1 (by simp [Offer.edges]) hL
  · exact hCert t.b hRoot.2 (by simp [Offer.edges]) hR

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

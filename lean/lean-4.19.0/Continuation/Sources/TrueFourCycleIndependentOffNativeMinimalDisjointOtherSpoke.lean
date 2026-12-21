module

public import TrueFourCycleIndependentOffNativeMinimalDisjointExactPaidPivot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- With two actual extra attachments, decode the other one using
the old alias x and the same actual accepted host. The paid pivot
edge is not mistaken for either of the extra spokes. -/
theorem off_native_two_extra_actual_other_spoke
    (C : DegreeGateCoverChart) (X : Finset Offer) (hAnc : DegreeGateAncestral X)
    (q : Offer) (hq : q∈X) (hqR : q∈C.roster) (x : ℕ)
    (hx : C.φ x=C.φ q.c) (z : Edge) (G : Graph) (hLive : Eligible G (C.physical q)) :
    let S := degreeGatePositiveSupport (degreeGatePriorBirths X q.c)
    let V := degreeGateEdgeVertices S
    let a := canonicalEdge (C.φ q.a) (C.φ x)
    let b := canonicalEdge (C.φ q.b) (C.φ x)
    x∈V → Set.InjOn C.φ ↑V →
    degreeGatePaintEdge C.φ z∈(C.physical q).edges →
    degreeGatePaintEdge C.φ z∉S.image (degreeGatePaintEdge C.φ) →
    a∉S.image (degreeGatePaintEdge C.φ) → b∉S.image (degreeGatePaintEdge C.φ) →
    ∃ u v : ℕ,u≠v ∧ u∈V.image C.φ ∧ v∈V.image C.φ ∧ canonicalEdge u v∈G ∧
      canonicalEdge u v≠degreeGatePaintEdge C.φ z ∧
      canonicalEdge u v∉S.image (degreeGatePaintEdge C.φ) := by
  intro S V a b hxV hInject hz hExtra ha hb
  have hParent : degreeGateBirthParent q∈S := degree_gate_prior_parent_mem X hAnc q hq
  have hVa : q.a∈V := mem_biUnion.mpr ⟨degreeGateBirthParent q,hParent,by simp [degreeGateBirthParent]⟩
  have hVb : q.b∈V := mem_biUnion.mpr ⟨degreeGateBirthParent q,hParent,by simp [degreeGateBirthParent]⟩
  have hp : degreeGatePaintEdge C.φ (degreeGateBirthParent q)∈S.image (degreeGatePaintEdge C.φ) :=
    mem_image_of_mem _ hParent
  obtain ⟨hA,hB,_⟩ := off_native_minimal_paid_spoke_split C X hAnc q hq hqR x hx z hz hExtra
  have hab : a≠b := by
    intro h
    have H := degree_gate_canonical_pair_cases (C.φ q.a) (C.φ x) (C.φ q.b) (C.φ x) h
    have hφ : C.φ q.a=C.φ q.b := H.elim And.left (fun H=>H.1.trans H.2)
    exact q.ab.ne (hInject hVa hVb hφ)
  have hNe (u v : ℕ) (h : canonicalEdge u v∈(C.physical q).edges) : u≠v := by
    intro he
    subst v
    simp [canonicalEdge,Offer.edges] at h
    have h1 := (C.physical q).ab
    have h2 := (C.physical q).bc
    omega
  have hEither : degreeGatePaintEdge C.φ z=a ∨ degreeGatePaintEdge C.φ z=b := by
    rw [←List.mem_toFinset,←C.label q hqR] at hz
    obtain ⟨e,he,hEq⟩ := mem_image.mp hz
    have hE : e=degreeGateBirthParent q ∨ e=(q.a,q.c) ∨ e=(q.b,q.c) := by
      simpa [degreeGateBirthParent,Offer.edges,or_assoc,or_left_comm,or_comm] using List.mem_toFinset.mp he
    rcases hE with rfl|rfl|rfl
    · exact False.elim (hExtra (hEq ▸ hp))
    · exact Or.inl (hEq.symm.trans (by simp [a,degreeGatePaintEdge,hx]))
    · exact Or.inr (hEq.symm.trans (by simp [b,degreeGatePaintEdge,hx]))
  rcases hEither with hZ|hZ
  · exact ⟨C.φ q.b,C.φ x,hNe _ _ hB,mem_image_of_mem _ hVb,mem_image_of_mem _ hxV,
      eligible_iff_edges.mp hLive _ hB,by rw [hZ]; exact hab.symm,hb⟩
  · exact ⟨C.φ q.a,C.φ x,hNe _ _ hA,mem_image_of_mem _ hVa,mem_image_of_mem _ hxV,
      eligible_iff_edges.mp hLive _ hA,by rw [hZ]; exact hab,ha⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

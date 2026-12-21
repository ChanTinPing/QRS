module

public import TrueFourCycleIndependentOffNativeMinimalDisjointFirstPaid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The strict first-repeat provider already pays a real old chord.
For a fixed realized duplicate x, that chord must be one of the
two x-attachments, since the pivot itself is ordinary and earlier.
We retain the exact two-extra versus one-ordinary split. -/
theorem off_native_minimal_paid_spoke_split
    (C : DegreeGateCoverChart) (X : Finset Offer) (hAnc : DegreeGateAncestral X)
    (q : Offer) (hq : q∈X) (hqR : q∈C.roster) (x : ℕ) (hx : C.φ x=C.φ q.c) (z : Edge) :
    let S := degreeGatePositiveSupport (degreeGatePriorBirths X q.c)
    let P := S.image (degreeGatePaintEdge C.φ)
    let a := canonicalEdge (C.φ q.a) (C.φ x)
    let b := canonicalEdge (C.φ q.b) (C.φ x)
    degreeGatePaintEdge C.φ z∈(C.physical q).edges →
    degreeGatePaintEdge C.φ z∉P →
    a∈(C.physical q).edges ∧ b∈(C.physical q).edges ∧
      ((a∉P ∧ b∉P) ∨ (a∈P ∧ b∉P) ∨ (a∉P ∧ b∈P)) := by
  classical
  intro S P a b hz hExtra
  have hParent : degreeGateBirthParent q∈S := degree_gate_prior_parent_mem X hAnc q hq
  have hPaintParent : degreeGatePaintEdge C.φ (degreeGateBirthParent q)∈P := mem_image_of_mem _ hParent
  have hSpoke1 : degreeGatePaintEdge C.φ (q.a,q.c) = a := by simp [a,degreeGatePaintEdge,hx]
  have hSpoke2 : degreeGatePaintEdge C.φ (q.b,q.c) = b := by simp [b,degreeGatePaintEdge,hx]
  have hA : a∈(C.physical q).edges := by
    rw [←hSpoke1,←List.mem_toFinset,←C.label q hqR]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [Offer.edges]))
  have hB : b∈(C.physical q).edges := by
    rw [←hSpoke2,←List.mem_toFinset,←C.label q hqR]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [Offer.edges]))
  have hTwo : degreeGatePaintEdge C.φ z=a ∨ degreeGatePaintEdge C.φ z=b := by
    rw [←List.mem_toFinset,←C.label q hqR] at hz
    obtain ⟨e,he,heq⟩ := mem_image.mp hz
    have hs : e=degreeGateBirthParent q ∨ e=(q.a,q.c) ∨ e=(q.b,q.c) := by
      simpa [degreeGateBirthParent,Offer.edges,or_comm,or_left_comm,or_assoc]
        using (List.mem_toFinset.mp he)
    rcases hs with rfl|rfl|rfl
    · exact False.elim (hExtra (heq ▸ hPaintParent))
    · exact Or.inl (heq.symm.trans hSpoke1)
    · exact Or.inr (heq.symm.trans hSpoke2)
  refine ⟨hA,hB,?_⟩
  by_cases h₁ : a∈P <;> by_cases h₂ : b∈P
  · exact False.elim (hExtra (hTwo.elim (fun h=>h.symm ▸ h₁) (fun h=>h.symm ▸ h₂)))
  · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
  · exact Or.inr (Or.inr ⟨h₁,h₂⟩)
  · exact Or.inl ⟨h₁,h₂⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

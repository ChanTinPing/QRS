module

public import TrueFourCycleHigherOffSharedFace
public import TrueFourCycleFirstExtraOffers
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- Follow the literal physical-resource parent link. A seed or excess
edge is its own anchor. In particular, births based on the sole excess
are allowed and have that excess anchor. -/
noncomputable def higherOffBirthAnchor {m : ℕ} (L : BirthLog m) (e : Edge) : Edge :=
  if _h : e∈within L.enrolled L.host then
    match _hp : L.resourceParent e with
    | none => e
    | some p => higherOffBirthAnchor L p
  else e
termination_by L.resourceRank e
decreasing_by
  exact L.asResourceForest.depth_strict e _h p _hp

theorem higher_off_birth_anchor_parent {m : ℕ} (L : BirthLog m)
    {e p : Edge} (he : e∈within L.enrolled L.host)
    (hp : L.resourceParent e=some p) :
    higherOffBirthAnchor L e=higherOffBirthAnchor L p := by
  rw [higherOffBirthAnchor, dite_eq_left he, hp]

theorem higher_off_birth_anchor_born {m : ℕ} (L : BirthLog m) (i : Fin m) (b : Bool) :
    higherOffBirthAnchor L (bornResource L i b)=higherOffBirthAnchor L (pivotResource L i) := by
  apply higher_off_birth_anchor_parent
  · exact L.ordinaryWithin (L.bornEdge_ordinary i b)
  · exact L.resourceParent_birth i b

/-- Every physical birth face is monochromatic in the extended palette,
including those with the sole excess as their real base. -/
theorem higher_off_birth_anchor_face {m : ℕ} (L : BirthLog m) {U : Offer}
    (hU : L.asEnrollment.birthFace U) :
    ∃ p,∀ e ∈ faceEdges U, higherOffBirthAnchor L e=p := by
  obtain ⟨i,hi⟩ := L.birthFace_index hU
  have hSet := L.birthFace_edges i hi
  refine ⟨higherOffBirthAnchor L (pivotResource L i),?_⟩
  intro e he
  rw [hSet] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · rfl
  · exact higher_off_birth_anchor_born L i false
  · exact higher_off_birth_anchor_born L i true

#print axioms higher_off_birth_anchor_face
end
end JSP960.TrueFourCycle

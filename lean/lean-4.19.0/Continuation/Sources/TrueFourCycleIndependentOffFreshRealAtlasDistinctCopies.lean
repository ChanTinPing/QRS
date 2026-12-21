module

public import TrueFourCycleIndependentOffFreshRealLinkArmAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Same physical meeting label yields two different formal copies
when the actual marked resource words differ. Both copies are
attached to the same formal anchor found by the arm-lift induction. -/
theorem off_fresh_same_atlas_distinct_meeting_copies
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (a v : ℕ)
    (hT : OffFreshFormalFocus S a v (degreeGateBirthParent t))
    (hU : OffFreshFormalFocus S a v (degreeGateBirthParent u))
    (hDiff : (degreeGateOfferAddress S hs t ht).1≠(degreeGateOfferAddress S hs u hu).1) :
    ∃ b c : ℕ, a≠b ∧ a≠c ∧ b≠c ∧ S.φ b=v ∧ S.φ c=v ∧
      degreeGateBirthParent t=canonicalEdge a b ∧ degreeGateBirthParent u=canonicalEdge a c := by
  obtain ⟨b,hPB,hB⟩ := hT
  obtain ⟨c,hPC,hC⟩ := hU
  have hTOrd := (S.ord (degreeGateBirthParent t) (S.live t ht).1).1
  have hUOrd := (S.ord (degreeGateBirthParent u) (S.live u hu).1).1
  have hL : a≠b ∧ degreeGateBirthParent t=canonicalEdge a b := by
    rcases hPB with h|h
    · rw [h] at hTOrd
      exact ⟨ne_of_lt hTOrd,by rw [h]; simp [canonicalEdge,min_eq_left hTOrd.le,max_eq_right hTOrd.le]⟩
    · rw [h] at hTOrd
      exact ⟨ne_of_gt hTOrd,by rw [h]; simp [canonicalEdge,min_eq_right hTOrd.le,max_eq_left hTOrd.le]⟩
  have hR : a≠c ∧ degreeGateBirthParent u=canonicalEdge a c := by
    rcases hPC with h|h
    · rw [h] at hUOrd
      exact ⟨ne_of_lt hUOrd,by rw [h]; simp [canonicalEdge,min_eq_left hUOrd.le,max_eq_right hUOrd.le]⟩
    · rw [h] at hUOrd
      exact ⟨ne_of_gt hUOrd,by rw [h]; simp [canonicalEdge,min_eq_right hUOrd.le,max_eq_left hUOrd.le]⟩
  have hBC : b≠c := by
    intro he
    apply hDiff
    change degreeGateResourceAddress S hs (degreeGateBirthParent t) (S.live t ht).1 =
      degreeGateResourceAddress S hs (degreeGateBirthParent u) (S.live u hu).1
    have hP : degreeGateBirthParent t=degreeGateBirthParent u := by rw [hL.2,hR.2,he]
    have hAddr : (⟨degreeGateBirthParent t, List.mem_toFinset.mpr (S.live t ht).1⟩ :
        ↥(S.graph.toFinset)) = ⟨degreeGateBirthParent u, List.mem_toFinset.mpr (S.live u hu).1⟩ :=
      Subtype.ext hP
    exact congrArg (fun p : ↥(S.graph.toFinset) =>
      degreeGateResourceAddress S hs p.1 (List.mem_toFinset.mp p.2)) hAddr
  exact ⟨b,c,hL.1,hR.1,hBC,hB,hC,hL.2,hR.2⟩

#print axioms off_fresh_same_atlas_distinct_meeting_copies
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

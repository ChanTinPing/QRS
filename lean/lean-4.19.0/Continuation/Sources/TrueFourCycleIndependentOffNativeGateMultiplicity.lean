module

public import TrueFourCycleIndependentOffNativeEqualRepeat
public import TrueFourCycleIndependentOffFreshNativeTipCount
public import BookJointSurvivalPairedCut
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

/-- Distinct painted focuses have one physical gate type at most.
This is on the actual roster, not a count of formal occurrences. -/
theorem off_native_two_distinct_focus_gate_card
    (T : Finset Offer) (e f : Edge) (hne : e≠f) :
    (T.filter (fun τ => e∈faceEdges τ ∧ f∈faceEdges τ)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  obtain ⟨he,hf⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨he',hf'⟩ := (Finset.mem_filter.mp hu).2
  exact offer_eq_of_two_edges hne he hf he' hf'

/-- In the equal-focus old-tip group, a whole row h is not
paid: each already enrolled label determines at most one offer. -/
theorem off_native_equal_focus_old_tip_card
    (T : Finset Offer) (a v : ℕ) (F : Finset ℕ) :
    ((offFreshIncidentOffers T a v).filter
      (fun τ=>degreeGateThird (canonicalEdge a v) τ∈F)).card≤F.card := by
  let W := (offFreshIncidentOffers T a v).filter
    (fun τ=>degreeGateThird (canonicalEdge a v) τ∈F)
  let q := degreeGateThird (canonicalEdge a v)
  have hI : Set.InjOn q (↑W : Set Offer) := by
    intro τ hτ σ hσ heq
    exact degree_gate_offer_third_injective (canonicalEdge a v) τ σ
      (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2 heq
  rw [←Finset.card_image_of_injOn hI]
  apply Finset.card_le_card
  intro b hb
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hb
  exact (Finset.mem_filter.mp hτ).2

#print axioms off_native_two_distinct_focus_gate_card
#print axioms off_native_equal_focus_old_tip_card
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

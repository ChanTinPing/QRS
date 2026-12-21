module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshTipReplacement
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- At the real common terminal edge, restoring the complete
fresh row only loses the labels in the full enrolled footprint.
This is a deterministic same-host count, not an expected degree. -/
theorem off_short_actual_fresh_row_relative
    (T : Finset Offer) (x y : ℕ) (U : Finset ℕ)
    (h ζ : ℝ)
    (hRow : |((offFreshIncidentOffers T x y).card:ℝ)-h|≤ζ*h) :
    let kept := (offFreshIncidentOffers T x y).filter
      (fun τ=>degreeGateThird (canonicalEdge x y) τ∉U)
    |((kept.card:ℝ)-h)|≤ζ*h+(U.card:ℝ) := by
  intro kept
  let full := offFreshIncidentOffers T x y
  let removed := full.filter (fun τ=>degreeGateThird (canonicalEdge x y) τ∈U)
  have hOld : removed.card≤U.card := off_native_equal_focus_old_tip_card T x y U
  have hCard : kept.card+removed.card=full.card := by
    have hDis : Disjoint kept removed := by
      apply Finset.disjoint_left.mpr
      intro τ hK hR
      exact (Finset.mem_filter.mp hK).2 (Finset.mem_filter.mp hR).2
    have hUnion : kept∪removed=full := by
      ext τ
      simp only [kept,removed,full,Finset.mem_filter,Finset.mem_union]
      tauto
    rw [←Finset.card_union_of_disjoint hDis,hUnion]
  have hc : (kept.card:ℝ)+(removed.card:ℝ)=(full.card:ℝ) := by exact_mod_cast hCard
  have hOld' : (removed.card:ℝ)≤U.card := by exact_mod_cast hOld
  have hR := abs_le.mp hRow
  apply abs_le.mpr
  constructor
  · linarith only [hc,hOld',hR.1]
  · linarith only [hc,hR.2,Nat.cast_nonneg (α:=ℝ) U.card,Nat.cast_nonneg (α:=ℝ) removed.card]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

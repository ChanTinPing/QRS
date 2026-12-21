module

public import TrueFourCycleIndependentOffShortRetainedFibreClockGlue
public import BookPrivateCavitySameMStaticTrueDegreeGateOfferBall
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_native_word_last_append (p : Option Offer) (P Q : DegreeGateWord) :
    degreeGateWordLast p (P++Q)=degreeGateWordLast (degreeGateWordLast p P) Q := by
  unfold degreeGateWordLast
  rw [List.getLast?_append]
  cases h : Q.getLast? <;> simp [h]

/-- Local suffix admission retains the actual previous triangle. -/
theorem off_native_allowed_word_glue (T : Finset Offer) (e : Edge) (p : Option Offer)
    (P Q : DegreeGateWord) :
    degreeGateAllowedWord T e p (P++Q) ↔
    degreeGateAllowedWord T e p P ∧
      degreeGateAllowedWord T (degreeGateWordEnd e P) (degreeGateWordLast p P) Q := by
  induction Q using List.reverseRecOn with
  | nil => simp [degreeGateAllowedWord]
  | append_singleton Q z ih =>
    rcases z with ⟨τ,v⟩
    rw [←List.append_assoc,degree_gate_allowed_word_snoc,degree_gate_allowed_word_snoc,ih,
      degree_gate_word_end_append,off_native_word_last_append]
    tauto

theorem off_native_mark_admission_glue
    (T : Finset Offer) (e : Edge) (d : ℕ) (P Q : DegreeGateWord) (τ : Offer) :
    DegreeGateWordOfferOK T e d (P++Q) τ ↔
      degreeGateAllowedWord T e none P ∧
      degreeGateAllowedWord T (degreeGateWordEnd e P) (degreeGateWordLast none P) Q ∧
      P.length+Q.length<d ∧ τ∈T ∧
      some τ≠degreeGateWordLast (degreeGateWordLast none P) Q ∧
      degreeGateWordEnd (degreeGateWordEnd e P) Q∈τ.edges := by
  unfold DegreeGateWordOfferOK
  rw [off_native_allowed_word_glue,List.length_append,off_native_word_last_append,
    degree_gate_word_end_append]
  tauto

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

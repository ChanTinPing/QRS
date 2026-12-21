module

public import BookPrivateCavitySameMStaticTrueDegreeGateChildChronology
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_word_end_append (e : Edge) (A B : DegreeGateWord) :
    degreeGateWordEnd e (A++B)=degreeGateWordEnd (degreeGateWordEnd e A) B := by
  unfold degreeGateWordEnd
  rw [List.getLast?_append]
  cases B.getLast? <;> simp

theorem degree_gate_word_last_append (p : Option Offer) (A B : DegreeGateWord) :
    degreeGateWordLast p (A++B)=degreeGateWordLast (degreeGateWordLast p A) B := by
  unfold degreeGateWordLast
  rw [List.getLast?_append]
  cases A.getLast? <;> cases B.getLast? <;> simp

theorem degree_gate_allowed_append (T : Finset Offer) (e : Edge) (p : Option Offer)
    (A B : DegreeGateWord) :
    degreeGateAllowedWord T e p (A++B) ↔ degreeGateAllowedWord T e p A ∧
      degreeGateAllowedWord T (degreeGateWordEnd e A) (degreeGateWordLast p A) B := by
  induction B using List.reverseRecOn with
  | nil => simp [degreeGateAllowedWord]
  | append_singleton B z ih =>
    obtain ⟨t,r⟩ := z
    rw [←List.append_assoc,degree_gate_allowed_word_snoc,degree_gate_allowed_word_snoc,ih,
      degree_gate_word_last_append,degree_gate_word_end_append]
    tauto

theorem degree_gate_profile_prefix_transport (e : Edge) (A B : DegreeGateWord) (t : Offer) :
    degreeGateOfferWordProfile e (A++B) t =
      (degreeGateOfferWordProfile (degreeGateWordEnd e A) B t).image (fun q=>A++q) := by
  simp only [degreeGateOfferWordProfile,degree_gate_word_end_append,image_insert,image_image,Function.comp_def,
    List.append_assoc]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffShortBackwardCompatibility
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Re-rooting locally at the incoming pivot adds no new admissibility
cost except the single first offer, which must differ from the earlier
word's last offer. Both local outgoing children stay distinct data. -/
theorem off_short_reroot_first_offer_exact
    (T : Finset Offer) (e : Edge) (p : Option Offer)
    (w : Offer×Edge) (L : DegreeGateWord) :
    degreeGateAllowedWord T e p (w::L) ↔
      degreeGateAllowedWord T e none (w::L) ∧ some w.1≠p := by
  rcases w with ⟨τ,f⟩
  simp [degreeGateAllowedWord,and_assoc,and_left_comm,and_comm]

theorem off_short_reroot_mark_word_exact
    (T : Finset Offer) (e : Edge) (d : ℕ) (P Q : DegreeGateWord)
    (τ t : Offer) (f : Edge) :
    DegreeGateWordOfferOK T e d (P++(τ,f)::Q) t ↔
      degreeGateAllowedWord T e none P ∧
      some τ≠degreeGateWordLast none P ∧
      DegreeGateWordOfferOK T (degreeGateWordEnd e P) (d-P.length) ((τ,f)::Q) t := by
  unfold DegreeGateWordOfferOK
  rw [off_native_allowed_word_glue,off_short_reroot_first_offer_exact,
    List.length_append,off_native_word_last_append,degree_gate_word_end_append]
  have hLast : degreeGateWordLast (degreeGateWordLast none P) ((τ,f)::Q) =
      degreeGateWordLast none ((τ,f)::Q) := by
    unfold degreeGateWordLast
    cases h : ((τ,f)::Q).getLast? with
    | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp h))
    | some x => simp [h]
  rw [hLast]
  have hLen : P.length+((τ,f)::Q).length<d ↔ ((τ,f)::Q).length<d-P.length := by omega
  rw [hLen]
  tauto

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

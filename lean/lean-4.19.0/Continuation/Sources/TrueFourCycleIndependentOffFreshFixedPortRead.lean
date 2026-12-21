module

public import TrueFourCycleIndependentOffFreshAnchoredSuffixInjective
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_fresh_label_tapes_eq_of_both_reads {A B : Type*}
    (L R : List (A×B)) (h₁ : L.map Prod.fst=R.map Prod.fst) (h₂ : L.map Prod.snd=R.map Prod.snd) :
    L=R := by
  induction L generalizing R with
  | nil =>
    cases R with
    | nil => rfl
    | cons r R => simp at h₁
  | cons l L ih =>
    cases R with
    | nil => simp at h₁
    | cons r R =>
      simp only [List.map_cons,List.cons.injEq] at h₁ h₂
      exact congrArg₂ List.cons (Prod.ext h₁.1 h₂.1) (ih _ h₁.2 h₂.2)

/-- The first orientation bit may be false if the actual ordered
entrance has its anchor in the second slot. It is carried by the
decoder; only the later suffix is forced to true. -/
theorem off_fresh_actual_rooted_word_of_prefix_and_reads
    (T : Finset Offer) (e : ℕ×ℕ) (p : Option Offer) (V W : DegreeGateWord) (k : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (hHead : V.take k=W.take k)
    (hTops : (degreeGateOrientedSuffix e k V).map Prod.fst=
      (degreeGateOrientedSuffix e k W).map Prod.fst)
    (hBits : (degreeGateOrientedSuffix e k V).map Prod.snd=
      (degreeGateOrientedSuffix e k W).map Prod.snd) :
    V=W := by
  have hRead := off_fresh_label_tapes_eq_of_both_reads _ _ hTops hBits
  have htV := degree_gate_oriented_take_allowed T e p V k hV
  have htW := degree_gate_oriented_take_allowed T e p W k hW
  have hW' := htW.2
  rw [←hHead] at hW'
  unfold degreeGateOrientedSuffix at hRead
  rw [←hHead] at hRead
  have hTail := degree_gate_oriented_words_injective T
    (degreeGateOrientedEnd e (V.take k)) (degreeGateWordLast p (V.take k))
    (V.drop k) (W.drop k) htV.2 hW' hRead
  rw [←List.take_append_drop k V,←List.take_append_drop k W,hHead,hTail]

#print axioms off_fresh_actual_rooted_word_of_prefix_and_reads
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

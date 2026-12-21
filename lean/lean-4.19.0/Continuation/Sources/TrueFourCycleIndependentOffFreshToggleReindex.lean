module

public import TrueFourCycleIndependentOffFreshNativeRootRelayCases
public import BookPrivateCavitySameMStaticTrueDegreeGatePrefixReplay
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedSingle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_fresh_prepend_candidate_injective (H : DegreeGateWord) :
    Function.Injective (degreeGatePrependCandidate H) := by
  intro q r h
  apply Prod.ext
  · exact List.append_cancel_left (congrArg Prod.fst h)
  · have hs := congrArg Prod.snd h
    exact hs

theorem off_fresh_prepend_candidate_comp (H V : DegreeGateWord) :
    degreeGatePrependCandidate H ∘ degreeGatePrependCandidate V=
      degreeGatePrependCandidate (H++V) := by
  funext q
  exact Prod.ext (List.append_assoc H V q.1).symm rfl

/-- Trim precisely one common formal prefix from both marks. Even if
their physical triangle labels agree, injective formal address
restriction commutes with the two Boolean switches. -/
theorem off_fresh_two_toggle_prepend (C : DegreeGateWordOffer→ℝ) (H : DegreeGateWord)
    (m n : DegreeGateWordOffer) (a b : Bool) :
    degreeGateTwoMarkClock C (degreeGatePrependCandidate H m)
      (degreeGatePrependCandidate H n) a b ∘ degreeGatePrependCandidate H =
    degreeGateTwoMarkClock (C∘degreeGatePrependCandidate H) m n a b := by
  funext z
  simp only [Function.comp_apply,degreeGateTwoMarkClock,
    (off_fresh_prepend_candidate_injective H).eq_iff]

theorem off_fresh_one_toggle_prepend (C : DegreeGateWordOffer→ℝ) (H : DegreeGateWord)
    (m : DegreeGateWordOffer) (a : Bool) :
    degreeGateOneMarkClock C (degreeGatePrependCandidate H m) a ∘
      degreeGatePrependCandidate H =
    degreeGateOneMarkClock (C∘degreeGatePrependCandidate H) m a := by
  funext z
  simp only [Function.comp_apply,degreeGateOneMarkClock,degreeGateTwoMarkClock,
    (off_fresh_prepend_candidate_injective H).eq_iff]

/-- In a split child, the mark from the sibling is outside the
injected prefix. Erase only that switch and retain the child's own. -/
theorem off_fresh_two_toggle_prepend_one_child
    (C : DegreeGateWordOffer→ℝ) (H : DegreeGateWord)
    (m n : DegreeGateWordOffer) (a b : Bool)
    (hn : ¬List.IsPrefix H n.1) :
    degreeGateTwoMarkClock C (degreeGatePrependCandidate H m) n a b ∘
      degreeGatePrependCandidate H =
    degreeGateOneMarkClock (C∘degreeGatePrependCandidate H) m a := by
  funext z
  have hN : degreeGatePrependCandidate H z≠n := by
    intro h
    apply hn
    exact ⟨z.1,congrArg Prod.fst h⟩
  simp [Function.comp_apply,degreeGateTwoMarkClock,degreeGateOneMarkClock,
    (off_fresh_prepend_candidate_injective H).eq_iff,hN]

#print axioms off_fresh_two_toggle_prepend
theorem off_fresh_two_toggle_prepend_other_child
    (C : DegreeGateWordOffer→ℝ) (H : DegreeGateWord)
    (m n : DegreeGateWordOffer) (a b : Bool)
    (hm : ¬List.IsPrefix H m.1) :
    degreeGateTwoMarkClock C m (degreeGatePrependCandidate H n) a b ∘
      degreeGatePrependCandidate H =
    degreeGateOneMarkClock (C∘degreeGatePrependCandidate H) n b := by
  have H' : degreeGateTwoMarkClock C m (degreeGatePrependCandidate H n) a b =
      degreeGateTwoMarkClock C (degreeGatePrependCandidate H n) m b a := by
    funext z
    simp [degreeGateTwoMarkClock,or_comm]
  rw [H']
  exact off_fresh_two_toggle_prepend_one_child C H n m b a hm

#print axioms off_fresh_one_toggle_prepend
#print axioms off_fresh_two_toggle_prepend_one_child
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

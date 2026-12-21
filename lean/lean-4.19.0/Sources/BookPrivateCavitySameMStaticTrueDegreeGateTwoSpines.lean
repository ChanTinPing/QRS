module

public import BookPrivateCavitySameMStaticTrueDegreeGateOneSpine
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_two_toggle_commute (C : DegreeGateWordOffer→ℝ) (m n : DegreeGateWordOffer)
    (a b : Bool) :
    degreeGateTwoMarkClock C m n a b =
      degreeGateOneMarkClock (degreeGateOneMarkClock C n b) m a := by
  funext q
  by_cases hm : q=m <;> by_cases hn : q=n <;> cases a <;> cases b <;>
    simp [degreeGateTwoMarkClock,degreeGateOneMarkClock,hm,hn]

theorem degree_gate_two_toggle_commute' (C : DegreeGateWordOffer→ℝ) (m n : DegreeGateWordOffer)
    (a b : Bool) :
    degreeGateTwoMarkClock C m n a b =
      degreeGateOneMarkClock (degreeGateOneMarkClock C m a) n b := by
  funext q
  by_cases hm : q=m <;> by_cases hn : q=n <;> cases a <;> cases b <;>
    simp [degreeGateTwoMarkClock,degreeGateOneMarkClock,hm,hn]

theorem degree_gate_second_bit_ne_zero_has_both_pivotal (F : Bool→Bool→Prop)
    (h : degreeGateSecondBit (fun a b=>degreeGateTruth (F a b)) ≠ 0) :
    (∃ a,¬(F a true↔F a false)) ∧ (∃ b,¬(F true b↔F false b)) := by
  constructor
  · apply Classical.byContradiction
    intro he
    apply h
    have hEq (a : Bool) : degreeGateTruth (F a true)=degreeGateTruth (F a false) := by
      apply congrArg degreeGateTruth
      apply propext
      exact not_not.mp (fun hbad=>he ⟨a,hbad⟩)
    simp only [degreeGateSecondBit,hEq]
    ring
  · apply Classical.byContradiction
    intro he
    apply h
    have hEq (b : Bool) : degreeGateTruth (F true b)=degreeGateTruth (F false b) := by
      apply congrArg degreeGateTruth
      apply propext
      exact not_not.mp (fun hbad=>he ⟨b,hbad⟩)
    simp only [degreeGateSecondBit,hEq]
    ring

theorem degree_gate_two_mark_spines (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (h : degreeGateSecondBit (fun a b=>degreeGateTruth
      (degreeGateDirectSurvives T d e p (degreeGateTwoMarkClock C m n a b) s)) ≠ 0) :
    (∃ a, degreeGateOneSpine T d e (degreeGateOneMarkClock C m a) s n ∧
      degreeGateOneSpineOff T d e p (degreeGateOneMarkClock C m a) s n) ∧
    (∃ b, degreeGateOneSpine T d e (degreeGateOneMarkClock C n b) s m ∧
      degreeGateOneSpineOff T d e p (degreeGateOneMarkClock C n b) s m) := by
  let F (a b : Bool) := degreeGateDirectSurvives T d e p (degreeGateTwoMarkClock C m n a b) s
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := degree_gate_second_bit_ne_zero_has_both_pivotal F h
  unfold F at ha hb
  simp only [degree_gate_two_toggle_commute'] at ha
  simp only [degree_gate_two_toggle_commute] at hb
  exact ⟨⟨a,degree_gate_one_mark_spine T d e p _ s n hn ha⟩,
    ⟨b,degree_gate_one_mark_spine T d e p _ s m hm hb⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

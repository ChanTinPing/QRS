module

public import BookPrivateCavitySameMStaticTrueDegreeGateSpineOffWitness
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_one_toggle_zero_or (C : DegreeGateWordOffer→ℝ) (m z : DegreeGateWordOffer)
    (a : Bool) :
    degreeGateOneMarkClock C m a z=C z ∨ degreeGateOneMarkClock C m a z=0 := by
  unfold degreeGateOneMarkClock degreeGateTwoMarkClock
  split <;> simp

theorem degree_gate_mixed_actual_off_witness (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (C : DegreeGateWordOffer→ℝ) (s : ℝ) (m n o : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (ho : o∈degreeGateDirectRoster T d e p)
    (h : degreeGateSecondBit (fun a b=>degreeGateTruth
      (degreeGateDirectSurvives T d e p (degreeGateTwoMarkClock C m n a b) s)) ≠ 0)
    (hV : DegreeGateSpineVisits e m.1 o.1 ∨ DegreeGateSpineVisits e n.1 o.1)
    (hOffM : ¬DegreeGateClockCone o m) (hOffN : ¬DegreeGateClockCone o n) :
    degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o := by
  obtain ⟨⟨a,ha,hOfficerN⟩,⟨b,hb,hOfficerM⟩⟩ := degree_gate_two_mark_spines T d e p C s m n hm hn h
  have hMove (u v : DegreeGateWordOffer) (bit : Bool)
      (hU : u∈degreeGateDirectRoster T d e p) (hUV : DegreeGateSpineVisits e u.1 o.1)
      (hOffU : ¬DegreeGateClockCone o u) (hOffV : ¬DegreeGateClockCone o v)
      (hS : degreeGateOneSpine T d e (degreeGateOneMarkClock C v bit) s u)
      (hSO : degreeGateOneSpineOff T d e p (degreeGateOneMarkClock C v bit) s u) :
      degreeGateFiniteConeFailure T d e C (degreeGateIncoming C s o.1) o := by
    let D := degreeGateOneMarkClock C v bit
    have hTime := degree_gate_spine_ancestor_or_sibling_time T d e C D s u o.1
      (fun z=>degree_gate_one_toggle_zero_or C v z bit) hS hUV
    have hF := degree_gate_pivot_spine_off_candidate T d e p D s u o hU ho hS hSO hUV hOffU
    rw [hTime] at hF
    apply (degree_gate_finite_cone_failure_congr T d e p D C _ o ho _).mp hF
    intro z _ hz
    exact degree_gate_one_mark_clock_inactive C v z bit (fun h=>hOffV (h ▸ hz))
  rcases hV with hM|hN
  · exact hMove m n b hm hM hOffM hOffN hb hOfficerM
  · exact hMove n m a hn hN hOffN hOffM ha hOfficerN

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

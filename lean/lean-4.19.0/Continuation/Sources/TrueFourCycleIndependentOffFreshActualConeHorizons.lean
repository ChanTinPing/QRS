module

public import TrueFourCycleIndependentOffFreshChartMarkRoster
public import BookPrivateCavitySameMStaticTrueDegreeGateSpinePathMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- All ancestors of a literal off-path or terminal cone are among the
selected positives. The two terminal cones use their true incoming
root clocks; they do not observe their own ordinary mark clocks. -/
theorem off_fresh_complete_cone_ancestors
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p) :
    let G := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected G m n
    let O := offFreshCompleteConeRoster G e m n
    ∀ o∈O,∀ q,DegreeGateStrictCone q o.1→q∈P := by
  intro G P O o ho q hAnc
  have hCases : o=m ∨ o=n ∨ o∈degreeGateMixedOff G e m n := by
    simpa only [O,offFreshCompleteConeRoster,mem_insert] using ho
  have hPath : DegreeGateStrictCone q m.1 ∨ DegreeGateStrictCone q n.1 := by
    rcases hCases with rfl|rfl|h
    · exact Or.inl hAnc
    · exact Or.inr hAnc
    · rcases (mem_filter.mp h).2.1 with hv|hv
      · exact Or.inl (degree_gate_strict_cone_visiting_ancestor e _ _ hv _ hAnc)
      · exact Or.inr (degree_gate_strict_cone_visiting_ancestor e _ _ hv _ hAnc)
  have hG : q∈G := hPath.elim (degree_gate_roster_ancestral T d e p m q hm)
    (degree_gate_roster_ancestral T d e p n q hn)
  exact mem_filter.mpr ⟨hG,hPath⟩

theorem off_fresh_full_positive_suffices_for_timings
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p) (s : ℝ) :
    let G := degreeGateDirectRoster T d e p
    let P := degreeGatePositiveSelected G m n
    let O := offFreshCompleteConeRoster G e m n
    ∀ x : (↥G→ℝ),
    let C := degreeGateDirectTapeExtend T d e p x
    let L := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer)
      (fun q=>x ⟨q.1,(filter_subset _ _) q.2⟩)
    (DegreeGatePositiveSpine C s m.1 ↔ DegreeGatePositiveSpine L s m.1) ∧
    (DegreeGatePositiveSpine C s n.1 ↔ DegreeGatePositiveSpine L s n.1) ∧
    (∀ o∈O,degreeGateIncoming C s o.1=degreeGateIncoming L s o.1) := by
  intro G P O x C L
  have hL (q : DegreeGateWordOffer) (hq : q∈P) : C q=L q := by
    let i : ↥P := ⟨q,hq⟩
    have hG : q∈G := (mem_filter.mp hq).1
    have hEq : (i : DegreeGateWordOffer)=q := rfl
    conv_rhs => rw [←hEq]
    unfold L degreeGateRestrictedTapeExtend
    rw [Subtype.val_injective.extend_apply]
    unfold C degreeGateDirectTapeExtend
    rw [dite_eq_left hG]
  have hM (q : DegreeGateWordOffer) (hq : DegreeGateStrictCone q m.1) : C q=L q :=
    hL q (mem_filter.mpr ⟨degree_gate_roster_ancestral T d e p m q hm hq,Or.inl hq⟩)
  have hN (q : DegreeGateWordOffer) (hq : DegreeGateStrictCone q n.1) : C q=L q :=
    hL q (mem_filter.mpr ⟨degree_gate_roster_ancestral T d e p n q hn hq,Or.inr hq⟩)
  exact ⟨degree_gate_positive_spine_congr C L s m.1 hM,
    degree_gate_positive_spine_congr C L s n.1 hN,
    fun o ho=>degree_gate_incoming_clocks_eq C L s o.1
      (fun q hq=>hL q (off_fresh_complete_cone_ancestors T d e p m n hm hn o ho q hq))⟩

#print axioms off_fresh_complete_cone_ancestors
#print axioms off_fresh_full_positive_suffices_for_timings
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

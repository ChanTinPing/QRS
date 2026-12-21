module

public import TrueFourCycleIndependentOffFreshOccurrenceFubini
public import BookPrivateCavitySameMStaticTrueDegreeGateVisitedFactor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

def offFreshCompleteConeRoster (U : Finset DegreeGateWordOffer) (e : Edge)
    (m n : DegreeGateWordOffer) : Finset DegreeGateWordOffer :=
  insert m (insert n (degreeGateMixedOff U e m n))

theorem off_fresh_strict_cone_length (u : DegreeGateWordOffer) (w : DegreeGateWord)
    (h : DegreeGateStrictCone u w) : u.1.length<w.length := by
  obtain ⟨r,hr⟩ := h
  have H := hr.length_le
  simp only [List.length_append,List.length_singleton] at H
  omega

theorem off_fresh_cone_length {u v : DegreeGateWordOffer}
    (h : DegreeGateClockCone u v) : u.1.length≤v.1.length := by
  rcases h with rfl|h
  · exact le_rfl
  · exact (off_fresh_strict_cone_length u v.1 h).le

theorem off_fresh_complete_cone_properties
    (U : Finset DegreeGateWordOffer) (e : Edge) (m n : DegreeGateWordOffer)
    (hm : m∈U) (hn : n∈U)
    (hmn : ¬DegreeGateClockCone m n) (hnm : ¬DegreeGateClockCone n m) :
    let O := offFreshCompleteConeRoster U e m n
    let P := degreeGatePositiveSelected U m n
    O⊆U ∧ P⊆U ∧
    (∀ u∈O,∀ v∈O,u≠v→
      Disjoint {z | DegreeGateClockCone u z} {z | DegreeGateClockCone v z}) ∧
    (∀ u∈O,∀ v∈P,¬DegreeGateClockCone u v) := by
  intro O P
  let Q := degreeGateMixedOff U e m n
  have hQ (q : DegreeGateWordOffer) (hq : q∈Q) :
      ¬DegreeGateClockCone m q ∧ ¬DegreeGateClockCone n q := by
    have hData := mem_filter.mp hq
    have forb (a : DegreeGateWordOffer) (u : DegreeGateWord)
        (hv : DegreeGateSpineVisits e u q.1) :
        DegreeGateStrictCone a q.1 → DegreeGateStrictCone a u :=
      degree_gate_strict_cone_visiting_ancestor e _ _ hv _
    constructor
    · rintro (he|hs)
      · exact hData.2.2.1 (Or.inl he.symm)
      · rcases hData.2.1 with hv|hv
        · exact (Nat.lt_irrefl _) (off_fresh_strict_cone_length m m.1 (forb _ _ hv hs))
        · exact hmn (Or.inr (forb _ _ hv hs))
    · rintro (he|hs)
      · exact hData.2.2.2 (Or.inl he.symm)
      · rcases hData.2.1 with hv|hv
        · exact hnm (Or.inr (forb _ _ hv hs))
        · exact (Nat.lt_irrefl _) (off_fresh_strict_cone_length n n.1 (forb _ _ hv hs))
  have hPair (q : DegreeGateWordOffer) (hq : q∈Q) :
      Disjoint {z | DegreeGateClockCone m z} {z | DegreeGateClockCone q z} ∧
      Disjoint {z | DegreeGateClockCone n z} {z | DegreeGateClockCone q z} :=
    ⟨off_fresh_mark_cones_separate m q (hQ q hq).1 (mem_filter.mp hq).2.2.1,
      off_fresh_mark_cones_separate n q (hQ q hq).2 (mem_filter.mp hq).2.2.2⟩
  have hSelectedM (v : DegreeGateWordOffer) (hv : v∈P) :
      ¬DegreeGateClockCone m v ∧ ¬DegreeGateClockCone n v := by
    constructor
    · intro h
      rcases (mem_filter.mp hv).2 with hs|hs
      · exact (not_lt_of_ge (off_fresh_cone_length h)) (off_fresh_strict_cone_length v m.1 hs)
      · exact hmn (degree_gate_clock_cone_trans h (Or.inr hs))
    · intro h
      rcases (mem_filter.mp hv).2 with hs|hs
      · exact hnm (degree_gate_clock_cone_trans h (Or.inr hs))
      · exact (not_lt_of_ge (off_fresh_cone_length h)) (off_fresh_strict_cone_length v n.1 hs)
  have hCases (v : DegreeGateWordOffer) (hv : v∈O) : v=m ∨ v=n ∨ v∈Q := by
    simpa only [O,offFreshCompleteConeRoster,Finset.mem_insert,Q] using hv
  refine ⟨?_,filter_subset _ _,?_,?_⟩
  · intro v hv
    rcases hCases v hv with rfl|rfl|h
    · exact hm
    · exact hn
    · exact (mem_filter.mp h).1
  · intro u hu v hv hNe
    rcases hCases u hu with rfl|rfl|hu <;> rcases hCases v hv with rfl|rfl|hv
    · exact (hNe rfl).elim
    · exact off_fresh_mark_cones_separate _ _ hmn hnm
    · exact (hPair _ hv).1
    · exact off_fresh_mark_cones_separate _ _ hnm hmn
    · exact (hNe rfl).elim
    · exact (hPair _ hv).2
    · exact (hPair _ hu).1.symm
    · exact (hPair _ hu).2.symm
    · exact degree_gate_mixed_off_disjoint U e m n _ hu _ hv hNe
  · intro u hu v hv
    rcases hCases u hu with rfl|rfl|hu
    · exact (hSelectedM _ hv).1
    · exact (hSelectedM _ hv).2
    · have hv' : v∈degreeGateMixedSelected U m n := by
        obtain ⟨hV,hAnc⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hV,hAnc.imp Or.inr Or.inr⟩
      exact degree_gate_mixed_off_avoid U e m n _ hu _ hv'

#print axioms off_fresh_complete_cone_properties
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

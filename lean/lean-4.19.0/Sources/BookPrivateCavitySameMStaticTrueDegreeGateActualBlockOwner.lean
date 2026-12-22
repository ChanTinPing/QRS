module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualOffPathBlocks
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateClockBlock (O P : Finset DegreeGateWordOffer) (q : DegreeGateWordOffer) :
    Option (Option {p // p∈O}) :=
  if h : ∃ p : {p // p∈O},DegreeGateClockCone p.1 q then some (some (Classical.choose h))
  else if q∈P then some none else none

theorem degree_gate_clock_block_off_iff (O P : Finset DegreeGateWordOffer)
    (hD : ∀ a∈O,∀ b∈O,a≠b→Disjoint ({x | DegreeGateClockCone a x}:Set DegreeGateWordOffer)
      {x | DegreeGateClockCone b x})
    (q : DegreeGateWordOffer) (p : {p // p∈O}) :
    degreeGateClockBlock O P q=some (some p) ↔ DegreeGateClockCone p.1 q := by
  unfold degreeGateClockBlock
  by_cases h : ∃ j : {j // j∈O},DegreeGateClockCone j.1 q
  · rw [dite_eq_left h]
    constructor
    · intro hEq
      have ha : Classical.choose h=p := Option.some.inj (Option.some.inj hEq)
      rw [←ha]
      exact Classical.choose_spec h
    · intro hp
      have hc : Classical.choose h=p := by
        apply Subtype.ext
        by_contra hne
        exact Set.disjoint_left.mp (hD _ (Classical.choose h).2 _ p.2 hne)
          (Classical.choose_spec h) hp
      rw [hc]
  · simp only [dite_eq_right h]
    constructor
    · intro hEq
      split at hEq <;> cases hEq
    · intro hp
      exact False.elim (h ⟨p,hp⟩)

theorem degree_gate_clock_block_selected_iff (O P : Finset DegreeGateWordOffer)
    (hD : ∀ a∈O,∀ b∈P,¬DegreeGateClockCone a b)
    (q : DegreeGateWordOffer) :
    degreeGateClockBlock O P q=some none ↔ q∈P := by
  unfold degreeGateClockBlock
  by_cases h : ∃ j : {j // j∈O},DegreeGateClockCone j.1 q
  · rw [dite_eq_left h]
    simp only [Option.some.injEq,reduceCtorEq,false_iff]
    obtain ⟨p,hp⟩ := h
    exact fun hq=>hD p.1 p.2 q hq hp
  · simp
    split <;> simp_all

/-- The global finite tape's off-path factor depends only on the
occurrences actually assigned to that cone block. -/
def degreeGateGlobalCandidateFailure (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (p : DegreeGateWordOffer) : Prop :=
  degreeGateCandidateFailure T d (degreeGateWordEnd e p.1)
    (C∘degreeGatePrependCandidate p.1) s p.2

theorem degree_gate_global_off_path_local (T : Finset Offer) (d : ℕ) (e : Edge)
    (C D : DegreeGateWordOffer→ℝ) (s : ℝ) (p : DegreeGateWordOffer)
    (h : ∀ q,DegreeGateClockCone p q→C q=D q) :
    degreeGateGlobalCandidateFailure T d e C s p ↔
      degreeGateGlobalCandidateFailure T d e D s p := by
  unfold degreeGateGlobalCandidateFailure
  apply degree_gate_candidate_failure_congr
  intro q hq
  apply h
  rcases hq with hq|⟨r,hr,hq⟩
  · subst q
    exact Or.inl (Prod.ext (List.append_nil _).symm rfl)
  · apply Or.inr
    obtain ⟨w,hw⟩ := hq
    refine ⟨r,w,?_⟩
    change (p.1++[(p.2,r)])++w=p.1++q.1
    rw [List.append_assoc,hw]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

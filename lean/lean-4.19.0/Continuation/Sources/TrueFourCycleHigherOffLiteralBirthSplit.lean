module

public import TrueFourCycleCappedMixedWitness
public import TrueFourCycleHigherOffTimedReplay
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section

/-- The induced seed is exact, so no excess can be present before the
first true invocation. This must not be used for a seed with omitted chords. -/
theorem higher_off_induced_seed_starts_empty {O C : Type*}
    {g : Graph} {os : List Offer} (P : Presentation O C g os) (seen : Finset ℕ) :
    extraSnapshot P (within seen g.toFinset) seen [] = ∅ := by
  simp [extraSnapshot, timelineVisits, invocations, firstIntroductions, listedBirthEdges]

/-- The very same pooled chronology supplies either the ordinary plus
 Optional sole-extra scaffold, or the threshold used by the actual
 capped mixed decoder. No disagreement about excess on the two branches. -/
theorem higher_off_literal_birth_split {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) (D : ℕ)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (seen : Finset ℕ) (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hRoots : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus) :
    let P := actualPresentation Root g os B hinit
    let xs := mixedTrace P D Js
    let seed := within seen g.toFinset
    ∃ (m : ℕ) (L : BirthLog m),
      L.host = g.toFinset ∧ L.seed = seed ∧ L.initial = seen ∧
      L.enrolled = advance P seen xs ∧ extraSnapshot P seed seen xs = L.extra ∧
      ((L.extra=∅ ∨ ∃ e, L.extra={e}) ∨ 2 ≤ (extraSnapshot P seed seen xs).card) := by
  classical
  intro P xs seed
  let hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset :=
    fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
  have H : Chronology P seen xs := mixedTrace_chronology P D Js seen hRoots
  let hs : seed ⊆ within seen g.toFinset := Finset.Subset.rfl
  let L := H.birthLog P hHost hCanon hs
  have hE : extraSnapshot P seed seen xs = L.extra := H.extraSnapshot_eq P hHost hCanon hs
  refine ⟨_, L, rfl, rfl, rfl, H.birthLog_enrolled P hHost hCanon hs, hE, ?_⟩
  by_cases hHigh : 2 ≤ L.extra.card
  · exact Or.inr (hE.symm ▸ hHigh)
  · have hSmall : L.extra.card = 0 ∨ L.extra.card = 1 := by omega
    rcases hSmall with h0 | h1
    · exact Or.inl (Or.inl (Finset.card_eq_zero.mp h0))
    · exact Or.inl (Or.inr (Finset.card_eq_one.mp h1))

#print axioms higher_off_induced_seed_starts_empty
#print axioms higher_off_literal_birth_split
end
end JSP960.TrueFourCycle

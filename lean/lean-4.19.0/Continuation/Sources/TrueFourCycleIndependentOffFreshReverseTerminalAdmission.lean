module

public import TrueFourCycleIndependentOffFreshTwoArmReadInjective
public import TrueFourCycleIndependentOffFreshReverseArm
public import BookPrivateCavitySameMStaticTrueDegreeGateDirectRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem off_fresh_reverse_word_end_at_meeting (a x v : ℕ) (face : ℕ→ℕ→Offer)
    (ys : List ℕ) :
    degreeGateWordEnd (degreeGateOrderedState (a,x))
      (offFreshReverseWord a face x (ys++[v])) = canonicalEdge a v := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change degreeGateWordEnd (degreeGateOrderedState (a,x))
      ([(face x y,degreeGateOrderedState (a,y))]++offFreshReverseWord a face y (ys++[v]))=_
    rw [degree_gate_word_end_append]
    exact ih y

/-- The actual fresh mark cannot be the inherited algebraic parent.
The forbidden support includes all three labels of that particular
previous positive candidate; this is stronger than excluding just
the two current endpoints. -/
theorem off_fresh_terminal_mark_avoids_parent
    (e : Edge) (F : Finset ℕ) (τ : Offer) (p : Option Offer)
    (hTip : degreeGateThird e τ∉F)
    (hParent : ∀ U : Offer,p=some U → U.a∈F ∧ U.b∈F ∧ U.c∈F) :
    some τ≠p := by
  intro he
  have hF := hParent τ he.symm
  apply hTip
  unfold degreeGateThird
  split_ifs
  · exact hF.2.2
  · exact hF.1
  · exact hF.2.1

/-- Turn one rebuilt chronological word and its selected eligible
fresh gate into the literal native marked roster. The same rule is
applied to each arm; neither forgets the inherited last parent. -/
theorem off_fresh_original_mark_mem_of_reverse_word
    (T : Finset Offer) (d a v : ℕ) (e : Edge) (p : Option Offer)
    (W : DegreeGateWord) (τ : Offer) (F : Finset ℕ)
    (hWord : degreeGateAllowedWord T e p W) (hDepth : W.length<d)
    (hEnd : degreeGateWordEnd e W=canonicalEdge a v)
    (hTip : τ∈offFreshActualTipOffers T a v F)
    (hParent : ∀ U : Offer,degreeGateWordLast p W=some U →
      U.a∈F ∧ U.b∈F ∧ U.c∈F) :
    (W,τ)∈degreeGateDirectRoster T d e p := by
  have hT := Finset.mem_filter.mp hTip
  obtain ⟨hMem,hMeet⟩ := Finset.mem_filter.mp hT.1
  apply (degree_gate_direct_roster_spec T d e p W τ).mpr
  exact ⟨hWord,hDepth,hMem,
    off_fresh_terminal_mark_avoids_parent (canonicalEdge a v) F τ _ hT.2 hParent,
    hEnd.symm ▸ hMeet⟩

#print axioms off_fresh_reverse_word_end_at_meeting
#print axioms off_fresh_original_mark_mem_of_reverse_word
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

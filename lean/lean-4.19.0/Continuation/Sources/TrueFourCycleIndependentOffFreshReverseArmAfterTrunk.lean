module

public import TrueFourCycleIndependentOffFreshReverseNoBacktrack
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Append one actual reconstructed arm to its already read physical
trunk. Both the entrance edge and the excluded parent come from
that trunk. The shared terminal candidate is attached after the
full raw word, at the real terminal meeting rim. -/
theorem off_fresh_admit_anchored_arm_after_trunk
    (G : Graph) (T : Finset Offer) (complete : ∀ τ,Eligible G τ → τ∈T)
    (d a x v : ℕ) (base τ : Offer) (e : Edge) (p : Option Offer)
    (P : DegreeGateWord) (Y : List ℕ) (F : Finset ℕ)
    (hTrunk : degreeGateAllowedWord T e p P)
    (hEntry : degreeGateWordEnd e P=canonicalEdge a x)
    (hPath : (x::(Y++[v])).IsChain (offFreshPhysicalLink G a))
    (hNB : offFreshNoBacktrack (x::(Y++[v])))
    (hEnter : offFreshEntranceAllowed (offFreshTotalFace a base) x
      (degreeGateWordLast p P) (Y++[v]))
    (hDepth : P.length+Y.length+1<d)
    (hMark : τ∈offFreshActualTipOffers T a v F)
    (hParent : ∀ U : Offer,degreeGateWordLast p
      (P++offFreshReverseWord a (offFreshTotalFace a base) x (Y++[v]))=some U →
      U.a∈F ∧ U.b∈F ∧ U.c∈F) :
    (P++offFreshReverseWord a (offFreshTotalFace a base) x (Y++[v]),τ)∈degreeGateDirectRoster T d e p := by
  let W := offFreshReverseWord a (offFreshTotalFace a base) x (Y++[v])
  have hLeg := off_fresh_reverse_legal_of_nonbacktrack G a base (Y++[v])
    x (degreeGateWordLast p P) hPath hNB hEnter
  obtain ⟨hW,_⟩ := off_fresh_reverse_actual_arm G T complete a base x
    (degreeGateWordLast p P) (Y++[v]) hLeg
  have hAllowed : degreeGateAllowedWord T e p (P++W) := by
    apply (degree_gate_allowed_append T e p P W).mpr
    refine ⟨hTrunk,?_⟩
    rw [hEntry]
    exact hW
  have hLength : (P++W).length<d := by
    rw [List.length_append,off_fresh_reverse_word_length,List.length_append,List.length_singleton,←Nat.add_assoc]
    exact hDepth
  have hEnd : degreeGateWordEnd e (P++W)=canonicalEdge a v := by
    rw [degree_gate_word_end_append,hEntry]
    exact off_fresh_reverse_word_end_at_meeting a x v (offFreshTotalFace a base) Y
  exact off_fresh_original_mark_mem_of_reverse_word T d a v e p (P++W) τ F
    hAllowed hLength hEnd hMark hParent

#print axioms off_fresh_admit_anchored_arm_after_trunk
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

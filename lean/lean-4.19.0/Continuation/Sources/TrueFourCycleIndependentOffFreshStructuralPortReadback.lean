module

public import TrueFourCycleIndependentOffFreshLiteralFixedCellCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Structural readback needs only the genuine live link sequence.
Parent exclusion is a separate admission fact, so this identity
can be used when decoding an already admitted original word. -/
theorem off_fresh_reverse_word_tops_from_link
    (G : Graph) (a : ℕ) (base : Offer) (Y : List ℕ) :
    ∀ x,(x::Y).IsChain (offFreshPhysicalLink G a) →
      (degreeGateOrientedWords (a,x)
        (offFreshReverseWord a (offFreshTotalFace a base) x Y)).map Prod.fst=Y := by
  induction Y with
  | nil => intros; rfl
  | cons y Y ih =>
    intro x hPath
    obtain ⟨hxy,hTail⟩ := List.isChain_cons_cons.mp hPath
    let τ := offFreshTotalFace a base x y
    have hThird : degreeGateThird (canonicalEdge a x) τ=y := by
      change degreeGateThird (canonicalEdge a x) (offFreshTotalFace a base x y)=y
      rw [off_fresh_total_face_of_link G a base x y hxy]
      exact (off_fresh_face_exact a x y hxy.2.1.symm hxy.2.2.1.symm hxy.1).2.1
    have hBit : degreeGateOrientedLabel (a,x) (τ,canonicalEdge a y)=(y,true) := by
      simp [degreeGateOrientedLabel,degreeGateOrderedState,hThird]
    have hNext : degreeGateOrientedNext (a,x) (y,true)=(a,y) := by simp [degreeGateOrientedNext]
    change ((degreeGateOrientedLabel (a,x) (τ,canonicalEdge a y))::
      degreeGateOrientedWords (degreeGateOrientedNext (a,x)
        (degreeGateOrientedLabel (a,x) (τ,canonicalEdge a y)))
        (offFreshReverseWord a (offFreshTotalFace a base) y Y)).map Prod.fst=y::Y
    rw [hBit,hNext,List.map_cons]
    exact congrArg (List.cons y) (ih y hTail)

#print axioms off_fresh_reverse_word_tops_from_link
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

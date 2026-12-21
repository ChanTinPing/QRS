module

public import TrueFourCycleIndependentOffFreshCanonicalCellRelative
public import TrueFourCycleIndependentOffFreshLongForkEntry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- A two-edge same-start return uses one physical face twice.
The descendant's inherited parent excludes the second occurrence. -/
theorem off_fresh_short_closed_two_steps_impossible
    (G : Graph) (a x y : ℕ) (base : Offer) (p : Option Offer) :
    ¬offFreshReverseLegal G a (offFreshTotalFace a base) x p [y,x] := by
  rintro ⟨hxy,_,hyx,hParent,_⟩
  have hEq : offFreshTotalFace a base x y=offFreshTotalFace a base y x := by
    rw [off_fresh_total_face_of_link G a base x y hxy,off_fresh_total_face_of_link G a base y x hyx]
    exact off_fresh_face_swap a x y hxy.2.1.symm hxy.2.2.1.symm hxy.1
  exact hParent (congrArg some hEq)

/-- Two same-port one-step arms ending at the same label are the
same actual marked object, not two separately paid query marks. -/
theorem off_fresh_short_same_port_one_each_excludes_pair
    (a x v : ℕ) (base τ : Offer) (_e : Edge) (P : DegreeGateWord) :
    let W := P++offFreshReverseWord a (offFreshTotalFace a base) x [v]
    ¬(((W,τ):DegreeGateWordOffer)≠(W,τ)) := by
  intro W
  simp

/-- Different-focus one-edge return is the literal omitted parent
triangle at the child port. -/
theorem off_fresh_short_other_port_one_step_is_parent
    (G : Graph) (a x y : ℕ) (base parent : Offer)
    (hEq : parent=offFreshTotalFace a base x y) :
    ¬offFreshReverseLegal G a (offFreshTotalFace a base) x (some parent) [y] := by
  rintro ⟨_,hAllowed,_⟩
  exact hAllowed (congrArg some hEq)

#print axioms off_fresh_short_closed_two_steps_impossible
#print axioms off_fresh_short_other_port_one_step_is_parent
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

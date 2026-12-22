module

public import TrueFourCycleIndependentOffFreshReverseFace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def offFreshTotalFace (a : ℕ) (base : Offer) (x y : ℕ) : Offer :=
  if h : (a≠x ∧ a≠y ∧ x≠y) then offFreshFace a x y h.1 h.2.1 h.2.2 else base

theorem off_fresh_total_face_of_link (G : Graph) (a : ℕ) (base : Offer)
    (x y : ℕ) (h : offFreshPhysicalLink G a x y) :
    offFreshTotalFace a base x y = offFreshFace a x y h.2.1.symm h.2.2.1.symm h.1 := by
  unfold offFreshTotalFace
  rw [dite_eq_left (show a≠x ∧ a≠y ∧ x≠y from ⟨h.2.1.symm,h.2.2.1.symm,h.1⟩)]

theorem off_fresh_reverse_actual_arm (G : Graph) (T : Finset Offer)
    (complete : ∀ τ, Eligible G τ → τ∈T)
    (a : ℕ) (base : Offer) (x : ℕ) (p : Option Offer) (ys : List ℕ)
    (h : offFreshReverseLegal G a (offFreshTotalFace a base) x p ys) :
    let W := offFreshReverseWord a (offFreshTotalFace a base) x ys
    degreeGateAllowedWord T (degreeGateOrderedState (a,x)) p W ∧
      degreeGateOrientedWords (a,x) W = ys.map (fun y => (y,true)) := by
  intro W
  constructor
  · refine off_fresh_reverse_word_allowed G T a (offFreshTotalFace a base) ?_ ys x p h
    intro x₀ y hxy
    rw [off_fresh_total_face_of_link G a base x₀ y hxy]
    exact off_fresh_face_in_live_roster G T complete a x₀ y hxy
  · refine off_fresh_reverse_word_readback G a (offFreshTotalFace a base) ?_ ys x p h
    intro x₀ y hxy
    rw [off_fresh_total_face_of_link G a base x₀ y hxy]
    exact (off_fresh_face_exact a x₀ y hxy.2.1.symm hxy.2.2.1.symm hxy.1).2.1

#print axioms off_fresh_reverse_actual_arm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

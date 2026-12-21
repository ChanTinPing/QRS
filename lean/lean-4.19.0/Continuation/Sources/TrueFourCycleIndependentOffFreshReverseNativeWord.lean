module

public import TrueFourCycleIndependentOffFreshNativeAnchorArm
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Convert forward link vertices to literal native candidate/child pairs.
The parent check is at the entrance and is inherited as the last face,
not discarded when only one of the two outward arms is nonempty. -/
def offFreshReverseWord (a : ℕ) (face : ℕ → ℕ → Offer) :
    ℕ → List ℕ → DegreeGateWord
  | _, [] => []
  | x, y::ys => (face x y, degreeGateOrderedState (a,y)) ::
      offFreshReverseWord a face y ys

def offFreshReverseLegal (G : Graph) (a : ℕ) (face : ℕ → ℕ → Offer) :
    ℕ → Option Offer → List ℕ → Prop
  | _, _, [] => True
  | x, p, y::ys => offFreshPhysicalLink G a x y ∧ p ≠ some (face x y) ∧
      offFreshReverseLegal G a face y (some (face x y)) ys

theorem off_fresh_reverse_word_length (a : ℕ) (face : ℕ → ℕ → Offer) (x : ℕ)
    (ys : List ℕ) : (offFreshReverseWord a face x ys).length = ys.length := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [offFreshReverseWord,List.length_cons,ih]

/-- The five local fields allow conversion at every native step. The only
global argument is the path induction; there is no terminal-edge law or
approximate pricing premise. -/
theorem off_fresh_reverse_word_allowed (G : Graph) (T : Finset Offer) (a : ℕ)
    (face : ℕ → ℕ → Offer)
    (localFace : ∀ x y, offFreshPhysicalLink G a x y →
      face x y ∈ T ∧
      degreeGateOrderedState (a,x) ∈ (face x y).edges ∧
      degreeGateOrderedState (a,y) ∈ (face x y).edges ∧
      degreeGateOrderedState (a,y) ≠ degreeGateOrderedState (a,x))
    (ys : List ℕ) : ∀ x p, offFreshReverseLegal G a face x p ys →
      degreeGateAllowedWord T (degreeGateOrderedState (a,x)) p
        (offFreshReverseWord a face x ys) := by
  induction ys with
  | nil => intro x p _; trivial
  | cons y ys ih =>
    intro x p h
    obtain ⟨hxy,hp,hrest⟩ := h
    obtain ⟨hT,h₀,h₁,hneq⟩ := localFace x y hxy
    refine ⟨hT,?_,h₀,h₁,hneq,ih y (some (face x y)) hrest⟩
    first | exact hp | exact Ne.symm hp

/-- Parent exclusion on the tail follows from non-backtracking, once a
fixed anchor triangle determines its two non-anchor vertices. -/
theorem off_fresh_reverse_legal_cons (G : Graph) (a : ℕ)
    (face : ℕ → ℕ → Offer) (x y z : ℕ) (ys : List ℕ) (p : Option Offer)
    (hxy : offFreshPhysicalLink G a x y)
    (hp : p ≠ some (face x y))
    (hyz : offFreshPhysicalLink G a y z) (hxz : x ≠ z)
    (hDetermine : face x y = face y z → x = z)
    (hTail : offFreshReverseLegal G a face z (some (face y z)) ys) :
    offFreshReverseLegal G a face x p (y::z::ys) := by
  exact ⟨hxy,hp,hyz,fun h => hxz (hDetermine (Option.some.inj h)),hTail⟩

/-- Exact inverse readback, in particular preserving the true bit on
each outward arm. The third-vertex hypothesis is local to the single
canonical face chosen from the frozen link. -/
theorem off_fresh_reverse_word_readback (G : Graph) (a : ℕ)
    (face : ℕ → ℕ → Offer)
    (third : ∀ x y, offFreshPhysicalLink G a x y →
      degreeGateThird (degreeGateOrderedState (a,x)) (face x y) = y)
    (ys : List ℕ) : ∀ x p, offFreshReverseLegal G a face x p ys →
    degreeGateOrientedWords (a,x) (offFreshReverseWord a face x ys) =
      ys.map (fun y => (y,true)) := by
  induction ys with
  | nil => intro x p _; rfl
  | cons y ys ih =>
    intro x p h
    obtain ⟨hxy,_,hTail⟩ := h
    have hb : degreeGateOrientedLabel (a,x) (face x y,degreeGateOrderedState (a,y)) =
        (y,true) := by
      unfold degreeGateOrientedLabel
      rw [third x y hxy]
      simp [degreeGateOrderedState]
    simp only [offFreshReverseWord,degreeGateOrientedWords,hb,
      degreeGateOrientedNext,if_true,List.map_cons]
    rw [ih y (some (face x y)) hTail]

#print axioms off_fresh_reverse_word_readback
#print axioms off_fresh_reverse_word_allowed
#print axioms off_fresh_reverse_legal_cons
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

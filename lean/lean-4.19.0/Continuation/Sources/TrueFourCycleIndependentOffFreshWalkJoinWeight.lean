module

public import TrueFourCycleIndependentOffFreshWalkTapeSplit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- Join the two pieces of the tape using s+t, so the definitional
recursion consumes the prefix (t) labels. The label at its end is
already accounted for as the suffix origin. -/
def offFreshJoinWalkCodes {I : Type*} :
    (t s : ℕ) → OffFreshWalkCode I t → OffFreshWalkCode I s→OffFreshWalkCode I (s+t)
  | 0,_,_,q=>q
  | t+1,s,p,q=>(p.1,offFreshJoinWalkCodes t s p.2 q)

theorem off_fresh_end_at_joined_cut {I : Type*}
    (s t : ℕ) :
    ∀ (x : I) (p : OffFreshWalkCode I t) (q : OffFreshWalkCode I s),
      offFreshWalkTapeLast (s+t) x (offFreshJoinWalkCodes t s p q)=
      offFreshWalkTapeLast s (offFreshWalkTapeLast t x p) q := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro x p q
    exact ih p.1 p.2 q

/-- Exact weight of a cut walk: the initial segment ends at its
actual tape endpoint and the rest starts there. There is no
conditioning cost because the two segments are from one tape. -/
theorem off_fresh_closed_weight_join {I : Type*} [DecidableEq I]
    (K : Matrix I I ℝ) (s t : ℕ) :
    ∀ (x y : I) (p : OffFreshWalkCode I t) (q : OffFreshWalkCode I s),
      offFreshWalkClosedWeight K (s+t) x (offFreshJoinWalkCodes t s p q) y =
      offFreshWalkClosedWeight K t x p (offFreshWalkTapeLast t x p) *
        offFreshWalkClosedWeight K s (offFreshWalkTapeLast t x p) q y := by
  induction t with
  | zero => intro x y p q; simp [offFreshJoinWalkCodes,offFreshWalkTapeLast,offFreshWalkClosedWeight]
  | succ t ih =>
    intro x y p q
    change K x p.1 * offFreshWalkClosedWeight K (s+t) p.1 (offFreshJoinWalkCodes t s p.2 q) y =
      (K x p.1*offFreshWalkClosedWeight K t p.1 p.2 (offFreshWalkTapeLast t p.1 p.2))*
        offFreshWalkClosedWeight K s (offFreshWalkTapeLast t p.1 p.2) q y
    rw [ih p.1 y p.2 q,mul_assoc]

/-- The endpoint test can be separated as an actual indicator.
Used to transfer a repeated or banned coordinate to a fixed
intermediate label in the matrix product. -/
theorem off_fresh_closed_weight_zero_if_other_end {I : Type*} [DecidableEq I]
    (K : Matrix I I ℝ) (m : ℕ) :
    ∀ x (p : OffFreshWalkCode I m) y, offFreshWalkTapeLast m x p≠y →
      offFreshWalkClosedWeight K m x p y=0 := by
  induction m with
  | zero =>
    intro x p y h
    change x≠y at h
    simp [offFreshWalkClosedWeight,h]
  | succ m ih =>
    intro x p y h
    change K x p.1*offFreshWalkClosedWeight K m p.1 p.2 y=0
    rw [ih p.1 p.2 y h,mul_zero]

#print axioms off_fresh_closed_weight_join
#print axioms off_fresh_closed_weight_zero_if_other_end
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

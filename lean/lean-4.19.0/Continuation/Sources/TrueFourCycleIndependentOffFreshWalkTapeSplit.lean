module

public import TrueFourCycleIndependentOffFreshBinaryWalkCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- Split the same literal label tape at a specified walk time.
The right tape begins just after the split; the shared fixed
vertex is not an independent extra label. -/
def offFreshWalkSplitEquiv (I : Type*) : (t s : ℕ) →
    OffFreshWalkCode I (t+s)≃OffFreshWalkCode I t×OffFreshWalkCode I s
  | 0,s => by
      rw [zero_add]
      exact ⟨fun q=>(PUnit.unit,q),Prod.snd,fun _=>rfl,fun q=>by cases q.1; rfl⟩
  | t+1,s => by
      rw [Nat.succ_add]
      change I×OffFreshWalkCode I (t+s)≃(I×OffFreshWalkCode I t)×OffFreshWalkCode I s
      exact ((Equiv.refl I).prodCongr (offFreshWalkSplitEquiv I t s)).trans
        (Equiv.prodAssoc I (OffFreshWalkCode I t) (OffFreshWalkCode I s)).symm

/-- The exact label after traversing the literal walk tape. -/
def offFreshWalkTapeLast {I : Type*} :
    (t : ℕ) → I → OffFreshWalkCode I t→I
  | 0,x,_=>x
  | t+1,_,q=>offFreshWalkTapeLast t q.1 q.2

theorem off_fresh_walk_weight_nonneg {I : Type*} [DecidableEq I]
    (K : Matrix I I ℝ) (hK : ∀ x y,0≤K x y) (m : ℕ) :
    ∀ x w y,0≤offFreshWalkClosedWeight K m x w y := by
  induction m with
  | zero => intro x w y; simp only [offFreshWalkClosedWeight]; split_ifs <;> norm_num
  | succ m ih =>
    intro x w y
    exact mul_nonneg (hK _ _) (ih _ _ _)

#print axioms offFreshWalkSplitEquiv
#print axioms off_fresh_walk_weight_nonneg
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

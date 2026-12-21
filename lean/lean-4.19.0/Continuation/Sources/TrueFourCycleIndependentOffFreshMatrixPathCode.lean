module

public import TrueFourCycleIndependentOffFreshEndpointMaskUnion
public import Mathlib.Data.Matrix.Basic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

universe u

/-- Finite native walk tape: one reached label per edge, no hidden
choice for the final endpoint. This representation is useful for
splitting the tape at a banned/repeated vertex. -/
def OffFreshWalkCode (I : Type u) : ℕ→Type u
  | 0 => PUnit
  | m+1 => I×OffFreshWalkCode I m

instance offFreshWalkCodeFintype {I : Type*} [Fintype I] (m : ℕ) :
    Fintype (OffFreshWalkCode I m) := by
  induction m with
  | zero => change Fintype PUnit; infer_instance
  | succ m ih =>
    letI := ih
    change Fintype (I×OffFreshWalkCode I m)
    infer_instance

def offFreshWalkClosedWeight {I : Type*} [DecidableEq I] (K : Matrix I I ℝ) :
    (m : ℕ) → I → OffFreshWalkCode I m → I → ℝ
  | 0,x,_,y => if x=y then 1 else 0
  | m+1,x,q,y => K x q.1 * offFreshWalkClosedWeight K m q.1 q.2 y

/-- Literal weighted finite walk tape equals the (x,y) matrix power.
No approximation or stationary weights enter this translation. -/
theorem off_fresh_sum_native_walk_weight {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (m : ℕ) :
    ∀ x y, (∑ q : OffFreshWalkCode I m,offFreshWalkClosedWeight K m x q y)=(K^m) x y := by
  induction m with
  | zero =>
    intro x y
    rw [pow_zero]
    simp [OffFreshWalkCode,offFreshWalkClosedWeight,Matrix.one_apply,eq_comm]
  | succ m ih =>
    intro x y
    change (∑ q : I×OffFreshWalkCode I m,K x q.1*offFreshWalkClosedWeight K m q.1 q.2 y)=_
    rw [Fintype.sum_prod_type,pow_succ',Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    change (∑ q : OffFreshWalkCode I m,K x z*offFreshWalkClosedWeight K m z q y)=_
    rw [←Finset.mul_sum,ih z y]

#print axioms off_fresh_sum_native_walk_weight
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffFreshMatrixPathCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

def offFreshWalkClosedOK {I : Type*} (A : I→I→Prop) :
    (m : ℕ) → I → OffFreshWalkCode I m → I → Prop
  | 0,x,_,y => x=y
  | m+1,x,q,y => A x q.1 ∧ offFreshWalkClosedOK A m q.1 q.2 y

def offFreshWalkClosedRoster {I : Type*} [Fintype I] (A : I→I→Prop)
    (m : ℕ) (x y : I) : Finset (OffFreshWalkCode I m) :=
  Finset.univ.filter (fun q=>offFreshWalkClosedOK A m x q y)

def offFreshNormalizedLink {I : Type*} (A : I→I→Prop) (h : ℝ) : Matrix I I ℝ :=
  fun x y => if A x y then h⁻¹ else 0

/-- On physical legal tapes the matrix product assigns exactly
h^-m, and zero on every other tape. -/
theorem off_fresh_binary_native_walk_weight {I : Type*} [DecidableEq I]
    (A : I→I→Prop) (h : ℝ) (m : ℕ) :
    ∀ x q y,offFreshWalkClosedWeight (offFreshNormalizedLink A h) m x q y =
      if offFreshWalkClosedOK A m x q y then (h⁻¹)^m else 0 := by
  induction m with
  | zero => intro x q y; simp [offFreshWalkClosedWeight,offFreshWalkClosedOK]
  | succ m ih =>
    intro x q y
    simp only [offFreshWalkClosedWeight,offFreshWalkClosedOK]
    rw [ih]
    unfold offFreshNormalizedLink
    by_cases hA : A x q.1 <;> by_cases hQ : offFreshWalkClosedOK A m q.1 q.2 y <;>
      simp [hA,hQ,pow_succ,mul_comm]

theorem off_fresh_normalized_link_endpoint_walk_count {I : Type*} [Fintype I] [DecidableEq I]
    (A : I→I→Prop) (h : ℝ) (m : ℕ) (x y : I) :
    ((offFreshWalkClosedRoster A m x y).card:ℝ)*(h⁻¹)^m=
      ((offFreshNormalizedLink A h)^m) x y := by
  rw [←off_fresh_sum_native_walk_weight]
  simp_rw [off_fresh_binary_native_walk_weight]
  rw [←Finset.sum_filter]
  simp [offFreshWalkClosedRoster,nsmul_eq_mul]

#print axioms off_fresh_normalized_link_endpoint_walk_count
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

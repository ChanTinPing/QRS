module

public import TrueFourCycleEffectiveSignedPrefixTwoArm
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedWholeInducedCorrection
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- Sum positive short/copy/exception bills over the same length roster.
This lemma is intentionally *not* used for the unrestricted signed matrix. -/
theorem effective_proxy_signed_positive_length_fold {V K : Type*} [Fintype V]
    (I : V → Type*) [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    (M : ∀ v,Matrix (I v) (I v) ℝ) (hM : ∀ v x y,0 ≤ M v x y)
    (S : Finset K) (X : K → ∀ v,Matrix (I v) (I v) ℝ) (B : K → ℝ)
    (h : ∀ L∈S,(∑ v,effectiveOccupiedAbs (M v) (X L v)) ≤ B L) :
    (∑ v,effectiveOccupiedAbs (M v) (∑ L∈S,X L v)) ≤ ∑ L∈S,B L := by
  classical
  calc
    _ ≤ ∑ v,∑ L∈S,effectiveOccupiedAbs (M v) (X L v) := by
      refine sum_le_sum fun v _ => ?_
      unfold effectiveOccupiedAbs
      calc
        _ ≤ ∑ x,∑ y,∑ L∈S,M v x y*|X L v x y| := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          rw [Matrix.sum_apply,←mul_sum]
          exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hM v x y)
        _ = ∑ x,∑ L∈S,∑ y,M v x y*|X L v x y| :=
          sum_congr rfl fun x _=>sum_comm
        _ = _ := sum_comm
    _ = (∑ L∈S,∑ v,effectiveOccupiedAbs (M v) (X L v)) := sum_comm
    _ ≤ _ := sum_le_sum h

#print axioms effective_proxy_signed_positive_length_fold
end
end JSP960.TrueFourCycle

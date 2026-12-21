module

public import TrueFourCycleEffectiveSignedPrefixTwoArm
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedNativeLongFour
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- Pay two grouped interior matrices and the already paired boundary. In
particular this norm step does not split the signed chronological series by
length, and cannot be applied to absolute values inserted before that sum. -/
theorem effective_proxy_signed_native_long_norm {V : Type*} [Fintype V]
    (I : V → Type*) [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    (M F A B C E : ∀ v,Matrix (I v) (I v) ℝ)
    (hM : ∀ v x y,0 ≤ M v x y)
    (hF : ∀ v x y,F v x y = A v x y + B v x y + C v x y + E v x y)
    {L R : ℝ}
    (hI : (∑ v,(effectiveOccupiedAbs (M v) (A v) +
        effectiveOccupiedAbs (M v) (B v))) ≤ L)
    (hE : (∑ v,effectiveOccupiedAbs (M v) (C v + E v)) ≤ R) :
    (∑ v,effectiveOccupiedAbs (M v) (F v)) ≤ L + R := by
  have hEq (v : V) : F v = (A v + B v) + (C v + E v) := by
    ext x y
    simp only [Matrix.add_apply,hF,add_assoc]
  calc
    _ ≤ ∑ v,((effectiveOccupiedAbs (M v) (A v) +
        effectiveOccupiedAbs (M v) (B v)) +
        effectiveOccupiedAbs (M v) (C v + E v)) := by
      refine sum_le_sum fun v _ => ?_
      rw [hEq v]
      exact (effective_occupied_abs_add_le (M v) _ _ (hM v)).trans
        (add_le_add_right (effective_occupied_abs_add_le (M v) _ _ (hM v)) _)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hI hE

#print axioms effective_proxy_signed_native_long_norm
end
end JSP960.TrueFourCycle

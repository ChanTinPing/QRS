module

public import TrueFourCycleEffectiveUnrestrictedWalkConvolution
public import TrueFourCycleEffectiveDysonMatrixChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unrestricted ordered path arms (with repeated labels still
present) are exactly the signed Dyson terms. This identity does not
license a signed bound after discarding repetitions. -/
theorem effective_unrestricted_walk_is_signed_dyson
    (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    (hChart : ∀ t,effectiveOperatorMatrix (F t)=W t)
    (k : ℕ) (a b : ℝ) :
    effectiveOperatorMatrix (orderedLinkDyson false a F (fun _=>1) k b) =
      (-1:ℝ)^k • effectiveUnrestrictedArm W k a b := by
  induction k generalizing b with
  | zero =>
    simp only [orderedLinkDyson,pow_zero,one_smul,effective_unrestricted_arm_zero]
    simpa only [map_one] using effective_operator_matrix_clm (1 : Matrix I I ℝ)
  | succ k ih =>
    ext i j
    rw [effective_ordered_dyson_matrix_recurrence false a F (fun _=>1) hF continuous_const]
    simp only [Bool.false_eq_true,ite_false,hChart,ih,Matrix.smul_apply,smul_eq_mul]
    rw [effective_unrestricted_arm_succ W hW k a b i j]
    simp_rw [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
    rw [intervalIntegral.integral_const_mul,pow_succ]
    ring

#print axioms effective_unrestricted_walk_is_signed_dyson
end
end JSP960.TrueFourCycle

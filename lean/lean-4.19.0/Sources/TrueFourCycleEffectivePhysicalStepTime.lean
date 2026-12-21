module

public import TrueFourCycleEffectiveDysonTimeChange
public import TrueFourCycleEffectivePhysicalWeightedLink
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
noncomputable section

/-- An ordinary anchored step has one arrival-spoke survival and one
rim survival. Their two Q factors cancel the physical marking-rate
Jacobian to leave exactly the directed normalized link weight. -/
theorem effective_normalized_step_weight {h u a x y : ℝ} :
    effectiveLinkPhaseRate h u *
      (a * (Real.exp (-u)*x) * (Real.exp (-u)*y)) = (a/h)*x*y := by
  have hQ : Real.exp (2*u)*(Real.exp (-u))^2=1 := by
    rw [pow_two,←Real.exp_add,←Real.exp_add]
    convert Real.exp_zero using 1
    ring
  calc
    _ = ((a/h)*x*y)*(Real.exp (2*u)*(Real.exp (-u))^2) := by
      unfold effectiveLinkPhaseRate
      ring
    _ = _ := by rw [hQ,mul_one]

theorem effective_normalized_weighted_matrix {I : Type*}
    (B : Matrix I I ℝ) (x y : I→I→ℝ) {h u : ℝ} :
    effectiveLinkPhaseRate h u • effectiveWeightedLink B
      (fun i j=>Real.exp (-u)*x i j) (fun i j=>Real.exp (-u)*y i j) =
      effectiveWeightedLink (fun i j=> B i j/h) x y := by
  ext i j
  exact effective_normalized_step_weight

theorem effective_normalized_weighted_operator {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℝ) (x y : I→I→ℝ) {h u : ℝ} :
    effectiveLinkPhaseRate h u • effectiveMatrixCLM (I:=I) (effectiveWeightedLink B
      (fun i j=>Real.exp (-u)*x i j) (fun i j=>Real.exp (-u)*y i j)) =
    effectiveMatrixCLM (I:=I) (effectiveWeightedLink (fun i j=> B i j/h) x y) := by
  rw [←map_smul,effective_normalized_weighted_matrix]

#print axioms effective_normalized_weighted_operator
#print axioms effective_normalized_weighted_matrix
end
end JSP960.TrueFourCycle

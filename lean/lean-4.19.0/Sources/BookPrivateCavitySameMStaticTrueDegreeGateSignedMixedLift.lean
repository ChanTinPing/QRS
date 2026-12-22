module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOperatorRows
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators ENNReal
noncomputable section
variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq E]

abbrev DegreeGateMixed (E T : Type*) := E → PiLp 1 (fun _ : T=>ℝ)

def degreeGateMixedLiftLinear (A : (E→ℝ)→L[ℝ] (E→ℝ)) :
    DegreeGateMixed E T→ₗ[ℝ] DegreeGateMixed E T where
  toFun X e := WithLp.toLp 1 (fun t=>A (fun j=>X j t) e)
  map_add' X Y := by
    funext e
    apply PiLp.ext
    intro t
    change A ((fun j=>X j t)+(fun j=>Y j t)) e=A (fun j=>X j t) e+A (fun j=>Y j t) e
    rw [map_add]
    rfl
  map_smul' c X := by
    funext e
    apply PiLp.ext
    intro t
    change A (c • (fun j=>X j t)) e=c*A (fun j=>X j t) e
    rw [ContinuousLinearMap.map_smul]
    rfl

theorem degree_gate_mixed_lift_linear_norm (A : (E→ℝ)→L[ℝ] (E→ℝ)) (X : DegreeGateMixed E T) :
    ‖degreeGateMixedLiftLinear A X‖≤‖A‖*‖X‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro e
  rw [PiLp.norm_eq_of_L1]
  have hd (t : T) : ((degreeGateMixedLiftLinear A X) e) t =
      ∑ j,degreeGateOperatorEntry A e j*X j t :=
    degree_gate_operator_as_row A _ e
  simp_rw [hd,Real.norm_eq_abs]
  calc
    _ ≤ ∑ t : T,∑ j : E,|degreeGateOperatorEntry A e j*X j t| :=
      sum_le_sum (fun t _=>Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j : E,(|degreeGateOperatorEntry A e j| * ‖X j‖) := by
      rw [Finset.sum_comm]
      simp_rw [abs_mul,←Finset.mul_sum,PiLp.norm_eq_of_L1,Real.norm_eq_abs]
    _ ≤ ∑ j,|degreeGateOperatorEntry A e j| *‖X‖ :=
      sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (norm_le_pi_norm X j) (abs_nonneg _))
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (degree_gate_operator_abs_row A e) (norm_nonneg _)

def degreeGateMixedLift (A : (E→ℝ)→L[ℝ] (E→ℝ)) :
    DegreeGateMixed E T→L[ℝ] DegreeGateMixed E T :=
  (degreeGateMixedLiftLinear (E:=E) (T:=T) A).mkContinuous ‖A‖ (degree_gate_mixed_lift_linear_norm (E:=E) (T:=T) A)

theorem degree_gate_mixed_lift_apply (A : (E→ℝ)→L[ℝ] (E→ℝ)) (X : DegreeGateMixed E T)
    (e : E) (t : T) : degreeGateMixedLift A X e t=A (fun j=>X j t) e := rfl

theorem degree_gate_mixed_lift_opNorm (A : (E→ℝ)→L[ℝ] (E→ℝ)) :
    ‖(degreeGateMixedLift A : DegreeGateMixed E T→L[ℝ] DegreeGateMixed E T)‖≤‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (degree_gate_mixed_lift_linear_norm A)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalMatrix
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset NormedSpace
open scoped Classical BigOperators ENNReal
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev DegreeGateOne (E : Type*) := PiLp 1 (fun _ : E=>ℝ)

def degreeGateToOne : (E→ℝ) ≃L[ℝ] DegreeGateOne E :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : E=>ℝ)).symm

theorem degree_gate_one_from_abs_column (A : (E→ℝ)→L[ℝ](E→ℝ)) (P : ℝ)
    (hP : 0≤P) (hCol : ∀ j,∑ i,|degreeGateOperatorEntry A i j|≤P) :
    ‖degreeGateConjugate degreeGateToOne A‖≤P := by
  let B := degreeGateConjugate degreeGateToOne A
  apply B.opNorm_le_bound hP
  intro f
  rw [PiLp.norm_eq_of_L1,PiLp.norm_eq_of_L1]
  have hA (i : E) : (B f) i=∑ j,degreeGateOperatorEntry A i j*f j :=
    degree_gate_operator_as_row A (fun i=>f i) i
  simp_rw [hA,Real.norm_eq_abs]
  calc
    _ ≤ ∑ i,∑ j,|degreeGateOperatorEntry A i j*f j| :=
      sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j,(∑ i,|degreeGateOperatorEntry A i j|)*|f j| := by
      rw [sum_comm]
      simp_rw [abs_mul,←sum_mul]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hCol j) (abs_nonneg _))

theorem degree_gate_one_from_symmetric_max_rows (A : (E→ℝ)→L[ℝ](E→ℝ))
    (hSym : ∀ i j,degreeGateOperatorEntry A i j=degreeGateOperatorEntry A j i) :
    ‖degreeGateConjugate degreeGateToOne A‖≤‖A‖ := by
  apply degree_gate_one_from_abs_column A _ (norm_nonneg _)
  intro j
  simpa only [hSym _ j] using degree_gate_operator_abs_row A j

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

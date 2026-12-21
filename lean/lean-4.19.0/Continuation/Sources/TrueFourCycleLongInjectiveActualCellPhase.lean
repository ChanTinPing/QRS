module

public import TrueFourCycleLongInjectiveCellPrice
public import TrueFourCycleLongInjectivePhaseLiteral
public import TrueFourCycleLongInjectivePhaseCube
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Predicted count before the scalar coefficient: h for the last
common triangle, 2h for each ordinary directed trunk step, and the
true anchored closing-path density. The six roles are not a global
unordered-to-ordered conversion. -/
def longInjectivePhaseCountPrediction (h d : ℝ) (k a b : ℕ) : ℝ :=
  (6*h/d)*2^k*h^(k+1+a+b)

def longInjectiveLeadingCoeff (h : ℝ) (k a b : ℕ) : ℝ :=
  (-1:ℝ)^(k+1+a+b)*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1

theorem longInjective_actual_phase_prediction_eq (h d : ℝ) (hh : 0<h) (k a b : ℕ) :
    longInjectivePhaseCountPrediction h d k a b*longInjectiveLeadingCoeff h k a b =
      (6*h/d)*degreeGateModelQ h 1*
        longInjectiveSignedPhaseAtom (degreeGateNormHorizon h) k a b := by
  unfold longInjectivePhaseCountPrediction longInjectiveLeadingCoeff longInjectiveSignedPhaseAtom
  rw [show (6*h/d*2^k*h^(k+1+a+b))*
        ((-1:ℝ)^(k+1+a+b)*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1) =
      (6*h/d*degreeGateModelQ h 1)*((-1:ℝ)^(k+1+a+b)*2^k*
        (h^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1)) by ring,
      longInjective_phase_literal_fork h hh]
  ring

/-- Safe relative error fold for each genuine shape, before the
finite signed sum. The material assumptions are exactly the
two-sided physical count and actual per-cell calibration. -/
theorem longInjective_actual_cell_phase_error
    (h d : ℝ) (hh : 0<h) (hd : 0<d) (k a b : ℕ)
    (count val ε η : ℝ) (_hCount : 0≤count) (_hε : 0≤ε) (hη : 0≤η)
    (hGeom : |count-longInjectivePhaseCountPrediction h d k a b|≤
      ε*longInjectivePhaseCountPrediction h d k a b)
    (hClock : |val-count*longInjectiveLeadingCoeff h k a b|≤
      η*count*|longInjectiveLeadingCoeff h k a b|) :
    let α := (6*h/d)*degreeGateModelQ h 1
    let M := longInjectiveSignedPhaseAtom (degreeGateNormHorizon h) k a b
    |val-α*M|≤(η*(1+ε)+ε)*|α*M| := by
  intro α M
  let C := longInjectivePhaseCountPrediction h d k a b
  let w := longInjectiveLeadingCoeff h k a b
  have hC : 0≤C := by unfold C longInjectivePhaseCountPrediction; positivity
  have hEq : C*w=α*M := longInjective_actual_phase_prediction_eq h d hh k a b
  have H : count≤(1+ε)*C := by
    have H := (abs_le.mp hGeom).2
    change count-C≤ε*C at H
    nlinarith
  have hA : |val-count*w|≤η*(1+ε)*C*|w| := by
    apply hClock.trans
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hη) (abs_nonneg w)
    convert hh using 1; ring
  have hB : |(count-C)*w|≤ε*C*|w| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hGeom (abs_nonneg w)
  rw [←hEq,abs_mul,abs_of_nonneg hC,
    show val-C*w=(val-count*w)+(count-C)*w by ring]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add hA hB).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

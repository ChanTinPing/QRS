module

public import TrueFourCycleLongInjectiveActualMiddleStep
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

theorem longInjective_degreeGateMean_continuous {I : Type*} [DecidableEq I]
    (F : Finset I→ℝ) (L : List I) (A : Finset I) :
    Continuous (degreeGateMean F L A) := by
  induction L generalizing A with
  | nil => exact continuous_const
  | cons x L ih =>
    exact ((continuous_const.sub continuous_id).mul (ih A)).add
      (continuous_id.mul (ih (insert x A)))

theorem longInjective_native_mark_dial_continuous
    (n d : ℕ) (G : Graph) (s : ℝ) (z : DegreeGateHostMarkedObject) :
    Continuous (fun a=>degreeGateNativeMarkedCoefficient n d G s a z) := by
  unfold degreeGateNativeMarkedCoefficient
  dsimp only
  split
  · split
    · exact longInjective_degreeGateMean_continuous _ _ _
    · exact continuous_const
  · exact continuous_const

theorem longInjective_actual_middle_score_continuous
    (n d q J : ℕ) (G : Graph) (Select : DegreeGateHostMarkedObject→Prop) (grad : Edge→ℝ) :
    Continuous (longInjectiveActualMiddleScore n d q J G Select grad) := by
  unfold longInjectiveActualMiddleScore
  refine (continuous_const.mul (continuous_finset_sum _ fun e _=>?_)).div_const _
  exact continuous_const.mul (continuous_finset_sum _ fun z _=>
    longInjective_native_mark_dial_continuous n d G 1 z)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDrift
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualLimitBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set intervalIntegral JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology Interval
noncomputable section

theorem degree_gate_actual_prefix_raw_drift_abs_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (haε : a≤2*sharedCutEta) (hcm : 6*c≤1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤lowerCommonSteps N,∀ base : Offer,
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => degreeGatePhysicalRawDriftAbs N G base)
        i 0 (physicalCompleteGraph N) ≤ degreeGateAbsolutePhysicalCap N i a c := by
  filter_upwards [degree_gate_actual_prefix_curvature_abs hc hca haε hcm] with N hM
  intro i hi base
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let G₀ := physicalCompleteGraph N
  let F := fun G b=>(1-b)*degreeGatePhysicalCurvLimitAbs N G base b
  have hF (G : Graph) : ContinuousOn (F G) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.mul (degree_gate_physical_curv_limit_abs_continuousOn N G base)
  refine (degree_gate_guarded_mean_mono_terminal A good _ (fun G=>∫ b in (0:ℝ)..1,F G b) i 0 G₀ ?_).trans ?_
  · intro G hg
    exact degree_gate_physical_raw_drift_abs_le N G base (complete_accepted_geometry hg.1.1.2.1).1
  · rw [degree_gate_guarded_mean_integral A good F hF]
    let Z := degreeGateAbsolutePhysicalCap N i a c
    have hFA : IntervalIntegrable (fun b=>guardedHostMean A good (fun G=>F G b) i 0 G₀) volume 0 1 :=
      (degree_gate_guarded_mean_continuousOn A good F hF i 0 G₀).intervalIntegrable_of_Icc zero_le_one
    have hZ : IntervalIntegrable (fun _ : ℝ=>Z) volume 0 1 := continuous_const.intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on zero_le_one hFA hZ (fun b hb=>?_)).trans_eq (by simp [Z])
    change guardedHostMean A good (fun G=>(1-b)*degreeGatePhysicalCurvLimitAbs N G base b) i 0 G₀ ≤ Z
    rw [guardedHostMean_mul]
    refine (mul_le_of_le_one_left ?_ (by linarith [hb.1])).trans (hM i hi base b hb)
    have H := degree_gate_guarded_mean_final_mono A good (fun _=>0)
      (fun G=>degreeGatePhysicalCurvLimitAbs N G base b) i 0 G₀ (fun G _=>by
        unfold degreeGatePhysicalCurvLimitAbs
        exact sum_nonneg (fun e _=>sum_nonneg (fun t _=>abs_nonneg _)))
    have h0 : guardedHostMean A good (fun _=>0) i 0 G₀=0 := by
      simpa using (guardedHostMean_mul A good (fun _=>1) 0 i 0 G₀)
    rwa [h0] at H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

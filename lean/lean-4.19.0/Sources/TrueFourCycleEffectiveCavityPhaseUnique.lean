module

public import TrueFourCycleEffectivePhysicalAnchorNativeWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Set Filter MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section

theorem effective_cavity_phase_physical_in_window {h : ℝ} (hh : 0<h) (x : ℝ) :
    degreeGateTime h (degreeGateWindowClamp (degreeGateNormHorizon h) x) ∈ Icc (0:ℝ) 1 := by
  let H := degreeGateNormHorizon h
  let t := degreeGateWindowClamp H x
  have hH : 0 ≤ H := by
    unfold H degreeGateNormHorizon
    exact div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have ht0 : 0≤t := le_min hH (le_max_left _ _)
  have htH : t≤H := min_le_left _ _
  change degreeGateTime h t∈Icc (0:ℝ) 1
  refine ⟨?_,?_⟩
  · unfold degreeGateTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  · rw [←degree_gate_normal_time_final h hh]
    unfold degreeGateTime
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) _) (by positivity)

/-- Different designated perturbation tags cannot produce different
unbanned base profiles: both at parameter 0 are the same marginal of
the original independent occurrence scanner. -/
theorem effective_cavity_phase_profile_unique
    {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (C : Catalog (E:=E) (T:=T)) (τ σ : T)
    (M P : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (hP : Tendsto (C.degreeGateParameterContinuousDepth σ) atTop (𝓝 P))
    {h : ℝ} (hh : 0<h) (e : E) (x : ℝ) :
    effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e x =
      effectiveCavityPhaseRatio C σ P h (degreeGateNormHorizon h) e x := by
  let s := degreeGateWindowClamp (degreeGateNormHorizon h) x
  have ht : degreeGateTime h s∈Icc (0:ℝ) 1 := effective_cavity_phase_physical_in_window hh x
  have h1 := effective_degree_cavity_native_all_phases C τ M hM e (degreeGateTime h s) ht
  have h2 := effective_degree_cavity_native_all_phases C σ P hP e (degreeGateTime h s) ht
  change Real.exp s * (C.degreeGateNativeTapeJet τ M e (degreeGateTime h s)).v 0 =
    Real.exp s * (C.degreeGateNativeTapeJet σ P e (degreeGateTime h s)).v 0
  rw [tendsto_nhds_unique h1 h2]

#print axioms effective_cavity_phase_profile_unique
end
end JSP960.TrueFourCycle

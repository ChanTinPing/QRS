module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostAnnealedBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostSchedulePhysical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter MeasureTheory intervalIntegral JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators Interval
noncomputable section

set_option maxHeartbeats 700000 in
theorem degree_gate_actual_annealed_raw_rate {a c ν : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (haη : a≤2*sharedCutEta) (hcm : 6*c≤1/2) (hν : 0<ν) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ, i≤lowerCommonSteps N→∀ base : Offer,
      let h := sharedBFLD N i
      let p := sharedBFLp N i
      guardedHostMean (physicalCompleteOffers N) (degreeGateStrongPrefix N r a)
        (fun g=>∑ e∈g.toFinset,|degreeGatePhysicalRawDrift N g base e|) i 0 (physicalCompleteGraph N)≤
      (N:ℝ)^ν*(√h)⁻¹*(N:ℝ)^2*p^2*h^2 := by
  have ha : 0<a := by linarith
  filter_upwards [degree_gate_actual_prefix_curvature_abs hc hca haη hcm,
    degree_gate_absolute_physical_polynomial_cap ha hc haη hν] with N hCurv hCap
  intro r i hi base h p
  let T := physicalCompleteOffers N
  let G := physicalCompleteGraph N
  let P := degreeGateStrongPrefix N r a
  let B := (N:ℝ)^ν*(√h)⁻¹*(N:ℝ)^2*p^2*h^2
  let F := fun g b=>(1-b)*degreeGatePhysicalCurvLimitAbs N g base b
  change guardedHostMean T P _ i 0 G≤B
  have hWeight : ContinuousOn (fun b : ℝ=>1-b) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hCont (g : Graph) : ContinuousOn (F g) (Set.Icc 0 1) :=
    hWeight.mul (degree_gate_physical_curv_limit_abs_continuousOn N g base)
  refine (degree_gate_guarded_mean_mono_terminal T P _ (fun g=>∫ b in (0:ℝ)..1,F g b) i 0 G ?_).trans ?_
  · intro g hg₀
    have hg : P i g := by simpa using hg₀
    have H := complete_accepted_geometry hg.1.1.1.2.1
    have hSupport : (physicalCompleteGraph N).toFinset.filter (fun e=>e∈g)=g.toFinset := by
      ext e
      constructor
      · intro he
        exact List.mem_toFinset.mpr (mem_filter.mp he).2
      · intro he
        have hE := H.2.2 e (List.mem_toFinset.mp he)
        apply mem_filter.mpr
        exact ⟨List.mem_toFinset.mpr (Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr hE)),List.mem_toFinset.mp he⟩
    have hInt := degree_gate_physical_raw_drift_abs_le N g base H.1
    unfold degreeGatePhysicalRawDriftAbs at hInt
    rwa [hSupport] at hInt
  · rw [degree_gate_guarded_mean_integral T P F hCont,←show (∫ _ in (0:ℝ)..1,B)=B by simp]
    have hC : IntervalIntegrable (fun b=>guardedHostMean T P (fun g=>F g b) i 0 G) volume 0 1 :=
      (degree_gate_guarded_mean_continuousOn T P F hCont i 0 G).intervalIntegrable_of_Icc zero_le_one
    apply intervalIntegral.integral_mono_on zero_le_one hC intervalIntegrable_const
    intro b hb
    have hb' : b∈Set.Icc (0:ℝ) 1 := hb
    have hN0 : 0≤(N:ℝ) := Nat.cast_nonneg _
    have hB : 0≤B := by dsimp [B]; positivity
    have hBase := degree_gate_guarded_mean_restrict T P (t4ActualGood N a)
      (fun g=>degreeGatePhysicalCurvLimitAbs N g base b)
      (fun g=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>abs_nonneg _) (fun _ _ h=>h.1) i 0 G
    have hEq (i : ℕ) : degreeAuxMass N i/degreeAuxMass N 0=sharedBFLp N i := by
      unfold sharedBFLp bflNoiseDensity degreeAuxMass; simp
    have hCap' := hCap i hi
    dsimp only at hCap'
    rw [degree_gate_density_physical_prefix,hEq] at hCap'
    have hC' : guardedHostMean T P (fun g=>degreeGatePhysicalCurvLimitAbs N g base b) i 0 G ≤ B :=
      hBase.trans ((hCurv i hi base b hb').trans (by exact hCap'))
    change guardedHostMean T P (fun g=>(1-b)*degreeGatePhysicalCurvLimitAbs N g base b) i 0 G≤B
    rw [guardedHostMean_mul]
    exact (mul_le_mul_of_nonneg_left hC' (sub_nonneg.mpr hb'.2)).trans
      (mul_le_of_le_one_left hB (by linarith only [hb'.1]))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

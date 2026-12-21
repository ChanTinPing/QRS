module

public import TrueFourCycleIndependentOffFreshNativeRegularRowCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral NormedSpace
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped ENNReal BigOperators Topology Classical
noncomputable section

/-- The same finite convergence yields a uniform ordinary retained
hit cap. This includes the named forced-switch types themselves,
without extracting a factor 1−a from their true descendant law. -/
theorem off_fresh_native_finite_named_hit_calibration (g : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible g q) (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)]
    {h r δ B P ε : ℝ} (hh : 0<h) (hr0 : 0<r) (hr : r≤1/4)
    (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P) (hε : 0<ε)
    (hSmall : degreeGateCavityError h (degreeGateNormHorizon h) r δ B P<r) :
    let C := physicalCatalog g T hT
    let H := degree_gate_physical_catalog_incident g T hT
    let K := degreeGateEdgeCatalog T
    (∀ w∈Set.Icc 0 (degreeGateNormHorizon h), ‖exp ℝ ((-w) • (C.degreeGateIncidence H).transition h)‖≤P) →
    (∀ e,((C.offers e).card:ℝ)/h≤B) →
    (∀ e,|1-((C.offers e).card:ℝ)/h|≤δ) →
    ∃ N,∀ n≥N,∀ (e : CutEdge g) (q : CutFace T),q∈C.offers e→∀ t∈Set.Icc (0:ℝ) 1,
      (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) n e.1 q.1 t).toReal ≤
        8*degreeGateNormHorizon h/h+ε := by
  intro C H K hOp hCount hRow
  have hCard (e : CutEdge g) : ((C.offers e).card:ℝ)≤Fintype.card (CutFace T) := by
    exact_mod_cast Finset.card_le_univ (C.offers e)
  obtain ⟨M,hM⟩ := degree_gate_depth_map_limit C τ a (by positivity) hCard
  have hH := degree_gate_true_closed_sharp_hits C H τ a (by positivity) hCard M hM
    hh hr0 hr hδ hB hP (degree_gate_physical_incidence_sparse g T hT τ a) hOp hCount hRow hSmall
  rw [Metric.tendsto_atTop] at hM
  obtain ⟨N,hN⟩ := hM ε hε
  refine ⟨N,?_⟩
  intro n hn e q hq t ht
  let u := Real.log (1+2*h*t)/2
  obtain ⟨hu,hut⟩ := degree_gate_normal_log_clock h t hh ht
  have hSim : |C.degGateDepth τ a n e q t-degreeGateNormalHit M h e q u|≤ε := by
    unfold degreeGateNormalHit
    rw [hut,extendMap,clipTime_of_mem ht]
    change |(C.degreeGateDepthMap τ a n ⟨t,ht⟩) (e,q)-M ⟨t,ht⟩ (e,q)|≤ε
    rw [←Real.dist_eq]
    exact (pointwise_dist_le (C.degreeGateDepthMap τ a n) M ⟨t,ht⟩ e q).trans (hN n hn).le
  rw [←degree_gate_native_branch_hit_transport g T hT τ a n e q t hq]
  change C.degGateDepth τ a n e q t ≤ _
  have hUp := (hH u hu ⟨(e,q),hq⟩).2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu.2 (by norm_num)) hh.le)
  linarith only [(abs_le.mp hSim).2,hUp]

#print axioms off_fresh_native_finite_named_hit_calibration
end
end JSP960.BookPrivateCavity

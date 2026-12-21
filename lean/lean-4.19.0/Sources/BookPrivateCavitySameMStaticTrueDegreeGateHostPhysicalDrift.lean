module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostGuardedIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set intervalIntegral JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology Interval
noncomputable section

def degreeGatePhysicalRawDriftAbs (N : ℕ) (G : Graph) (base : Offer) : ℝ :=
  let A := physicalCompleteOffers N
  let F := fun (e : Edge) H=>degreeGatePhysicalRootPay clockMeasure e.1 e.2 base A H
  ∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
  |∑ t∈liveProposals A G,(F e (removeOffer G t)-F e G)|

theorem degree_gate_exact_physical_drift (N : ℕ) (G : Graph) (base : Offer)
    (e : Edge) (he : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)) (hG : G.Nodup) :
    let A := physicalCompleteOffers N
    let T := liveProposals A G
    let F := degreeGatePhysicalRootPay clockMeasure e.1 e.2 base A
    (∑ t∈T,(F (removeOffer G t)-F G)) =
      ∑ t∈T,∫ a in (0:ℝ)..1,(1-a)*degreeGateNativeRootCurvLimit N G e t base a := by
  intro A T F
  have hE := physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)
  have hCanon : canonicalEdge e.1 e.2=e :=
    Prod.ext (min_eq_left hE.1.le) (max_eq_right hE.1.le)
  obtain ⟨K,hK,hEq⟩ := degree_gate_physical_root_curvature_witness clockMeasure e.1 e.2 base A G hG
    (hCanon.symm ▸ (mem_filter.mp he).2)
  rw [hEq]
  apply sum_congr rfl
  intro t ht
  apply intervalIntegral.integral_congr
  intro a ha
  have ha' : a∈Set.Icc 0 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ha
  have hTrue := ((hK t ht).tendsto_at ha')
  have hRight := ((degree_gate_native_root_curv_limit N G e t base hE.1.le).tendsto_at ha')
  have hE' : ∀ d,degreeGateDirectCurv T d e none 1 t a =
      degreeGateSyncCurv (degreeGateCoverStart e.1 e.2 base) T (0,1) (fun _=>true) t d a := by
    intro d
    simpa only [hCanon] using degree_gate_direct_curv_eq_physical e.1 e.2 base T d t ha'
  have hLeft := hTrue.congr (fun d=>(hE' d).symm)
  change (1-a)*K t a=(1-a)*degreeGateNativeRootCurvLimit N G e t base a
  rw [tendsto_nhds_unique hLeft hRight]

theorem degree_gate_physical_raw_drift_abs_le (N : ℕ) (G : Graph) (base : Offer) (hG : G.Nodup) :
    degreeGatePhysicalRawDriftAbs N G base ≤
      ∫ a in (0:ℝ)..1, (1-a)*degreeGatePhysicalCurvLimitAbs N G base a := by
  let X := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  let T := liveProposals (physicalCompleteOffers N) G
  let K := fun e t=>degreeGateNativeRootCurvLimit N G e t base
  let F := fun e t a => (1-a)*|K e t a|
  have hK (e : Edge) (he : e∈X) (t : Offer) : ContinuousOn (K e t) (Set.Icc 0 1) :=
    degree_gate_native_root_curv_continuousOn N G e t base
      (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.le
  have hWeight : ContinuousOn (fun a : ℝ=>1-a) (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hF (e : Edge) (he : e∈X) (t : Offer) : IntervalIntegrable (F e t) volume 0 1 :=
    (hWeight.mul (hK e he t).abs).intervalIntegrable_of_Icc zero_le_one
  have hSum (e : Edge) (he : e∈X) : IntervalIntegrable (fun a=>∑ t∈T,F e t a) volume 0 1 :=
    (continuousOn_finset_sum _ (fun t _=>hWeight.mul (hK e he t).abs)).intervalIntegrable_of_Icc zero_le_one
  have hIntegrals : (∫ a in (0:ℝ)..1, (1-a)*degreeGatePhysicalCurvLimitAbs N G base a) =
      ∑ e∈X,∑ t∈T,∫ a in (0:ℝ)..1,F e t a := by
    change (∫ a in (0:ℝ)..1, (1-a)*(∑ e∈X,∑ t∈T,|K e t a|)) = _
    simp only [mul_sum]
    rw [intervalIntegral.integral_finset_sum hSum]
    exact sum_congr rfl (fun e he=>intervalIntegral.integral_finset_sum (fun t _=>hF e he t))
  rw [hIntegrals]
  apply sum_le_sum
  intro e he
  rw [degree_gate_exact_physical_drift N G base e he hG]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro t _
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro a ha
  have ha' : a∈Set.Icc 0 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ha
  change |(1-a)*K e t a|=(1-a)*|K e t a|
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha'.2)]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

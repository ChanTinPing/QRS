module

public import TerminalEdgeMassNativePrefixWeightedPhysicalFirst
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterActualFlow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory intervalIntegral JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1000000 in
theorem degree_gate_physical_one_cut_first_deriv (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (s : ℝ) (hs : s∈Ioo 0 S) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    HasDerivAt (fun t=>(Z t e).d 0)
      ((C.degreeGateParameterLogForce τ (Z s) (Y s) h e).d 0) s := by
  intro C Z Y
  let F (t : ℝ) := (C.degreeGateParameterLogForce τ (Z t) (Y t) h e).d 0
  have hZ (i : CutEdge g) := degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut i
  have hY (i : CutEdge g) (q : CutFace T) := degree_gate_parameter_clamped_hit_joint M h S i q
  have hP (i : CutEdge g) (q : CutFace T) (a t : ℝ) : (Y t i q).v a≠1 :=
    (degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut t i q a).ne
  have hPair : Continuous (fun t : ℝ => ((0:ℝ),t)) := continuous_const.prodMk continuous_id
  have hJoint : DegreeGateParameterJet.JointContinuous
      (fun t=>C.degreeGateParameterLogForce τ (Z t) (Y t) h e) :=
    degree_gate_parameter_logForce_joint C τ Z Y h e hZ hY hP
  have hMid : Continuous (fun p : ℝ×ℝ=>(C.degreeGateParameterLogForce τ (Z p.2) (Y p.2) h e).d p.1) :=
    hJoint.2.1
  have hF : Continuous F := by
    have hTmp : Continuous ((fun p : ℝ×ℝ=>(C.degreeGateParameterLogForce τ (Z p.2) (Y p.2) h e).d p.1) ∘
      (fun t : ℝ => ((0:ℝ),t))) := hMid.comp hPair
    exact hTmp
  have hInt : HasDerivAt (fun t=>∫ u in (0:ℝ)..t,F u) (F s) s :=
    integral_hasDerivAt_right (hF.intervalIntegrable 0 s)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have Hs : HasDerivAt (fun t=>(Z t e).d 0) (F s) s := by
    apply hInt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have H := degree_gate_parameter_actual_flow C τ M hM h S hh hS hCut
      (fun i q hq=>degree_gate_physical_catalog_incident g T hw i q hq) t (Ioo_subset_Icc_self ht)
    exact (H.1 e).2.1 (show (0:ℝ)∈Set.Icc 0 1 by simp)
  exact Hs

set_option maxHeartbeats 2200000 in
theorem degree_gate_physical_weighted_first_ode (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (s : ℝ) (hs : s∈Ioo 0 S) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let z := degreeGateLiftCutEdge g (fun i=>(Z s i).v 0)
    let y := degreeGateLiftCutFace g T (fun i q=>(Y s i q).v 0)
    let J := degreeGateLiftCutEdge g (fun i=>(Z s i).d 0)
    let D := degreeGateLiftCutFace g T (fun i q=>degreeGateLogDenomD (Y s i q).v (Y s i q).d 0)
    let W := fun q=>Real.exp (∑ f∈q.edges.toFinset,(z f-Real.log (1-y f q)))
    let b := fun f=>Real.exp (-z f)
    let A := degreeGateWeightedAdj T h W b
    HasDerivAt (fun t=>(Z t e).d 0)
      ((∑ f∈g.toFinset,A e.val f*(degreeGateIncWeight τ.val f-J f))-
        (2*(b e.val/h)*W τ.val)*degreeGateIncWeight τ.val e.val-
        (b e.val/h)*(∑ q∈T.filter (fun q=>e.val∈q.edges),W q*∑ f∈q.edges.toFinset,D f q)) s := by
  intro C Z Y z y J D W b A
  have Hs := degree_gate_physical_one_cut_first_deriv g T hw τ M hM h S hh hS hCut s hs e
  change HasDerivAt (fun t=>(Z t e).d 0) ((C.degreeGateParameterLogForce τ (Z s) (Y s) h e).d 0) s at Hs
  rw [degree_gate_physical_weighted_first_force g T hw τ (Z s) (Y s) h e] at Hs
  exact Hs

#print axioms degree_gate_physical_weighted_first_ode
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

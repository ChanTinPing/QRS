module

public import TerminalEdgeMassNativePrefixRawHitForce
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterActualFlow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section

theorem degree_gate_physical_raw_hit_remainder (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (s : ℝ) (hs : s∈Set.Icc 0 S) (e : CutEdge g) (q : CutFace T)
    (hq : q∈(physicalCatalog g T hw).offers e) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let z := fun t=>degreeGateLiftCutEdge g (fun i=>(Z t i).v 0)
    let y := fun t=>degreeGateLiftCutFace g T (fun i q=>(Y t i q).v 0)
    let J := fun t=>degreeGateLiftCutEdge g (fun i=>(Z t i).d 0)
    let D := fun t=>degreeGateLiftCutFace g T
      (fun i q=>degreeGateLogDenomD (Y t i q).v (Y t i q).d 0)
    let W := fun t q=>Real.exp (∑ f∈q.edges.toFinset,(z t f-Real.log (1-y t f q)))
    let b := fun t f=>Real.exp (-z t f)
    let k := if degreeGateAttenuated e.val q.val τ.val then (1:ℝ) else 0
    let w := fun t=>b t e.val*W t q.val*(1-y t e.val q.val)
    (Y s e q).d 0+s*k/h=
      ∫ t in (0:ℝ)..s,((1-w t)*k+w t*(∑ f∈q.val.edges.toFinset.erase e.val,(J t f+D t f q.val)))/h := by
  intro C Z Y z y J D W b k w
  have hi := degree_gate_parameter_actual_flow C τ M hM h S hh hS hCut
      (fun i t ht=>degree_gate_physical_catalog_incident g T hw i t ht) s hs
  have hEq := (hi.2 e q hq).2.1 (show (0:ℝ)∈Set.Icc 0 1 by simp)
  change (Y s e q).d 0=∫ t in (0:ℝ)..s,(C.degreeGateParameterBody τ (Z t) (Y t) h e q).d 0 at hEq
  have hF (t : ℝ) :
      (C.degreeGateParameterBody τ (Z t) (Y t) h e q).d 0=
      (w t/h)*((∑ f∈q.val.edges.toFinset.erase e.val,(J t f+D t f q.val))-k) :=
    degree_gate_physical_first_hit_force g T hw τ (Z t) (Y t) h e q hq
      (degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut t e q 0)
  have hJoint :
      DegreeGateParameterJet.JointContinuous (fun t=>C.degreeGateParameterBody τ (Z t) (Y t) h e q) := by
    apply degree_gate_parameter_body_joint
    · exact degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut
    · intro i
      exact degree_gate_parameter_clamped_hit_joint M h S i q
    · intro i a t
      exact (degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut t i q a).ne
  have hD₁ : Continuous ((fun p : ℝ×ℝ=>(C.degreeGateParameterBody τ (Z p.2) (Y p.2) h e q).d p.1) ∘
      (fun t : ℝ=>((0:ℝ),t))) := hJoint.2.1.comp (continuous_const.prodMk continuous_id)
  have hCont : Continuous (fun t=>(C.degreeGateParameterBody τ (Z t) (Y t) h e q).d 0) := hD₁
  have hOne (t : ℝ) :
      ((1-w t)*k+w t*(∑ f∈q.val.edges.toFinset.erase e.val,(J t f+D t f q.val)))/h =
         (C.degreeGateParameterBody τ (Z t) (Y t) h e q).d 0+k/h := by
    rw [hF]
    ring
  simp_rw [hOne]
  rw [intervalIntegral.integral_add (hCont.intervalIntegrable 0 s) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,←hEq]
  ring

#print axioms degree_gate_physical_raw_hit_remainder
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

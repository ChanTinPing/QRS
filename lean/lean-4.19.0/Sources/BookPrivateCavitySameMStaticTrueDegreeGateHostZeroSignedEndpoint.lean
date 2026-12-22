module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLateSecondPacket
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroSecondActual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalMatrix
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 850000 in
theorem degree_gate_physical_zero_signed_endpoint (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (h S K ζ : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (hSK : S≤K)
    (hK : 1≤K) (hζ : 1/h≤ζ) :
    let C := physicalCatalog g T hw
    let A := degreeGatePhysicalC g T hw h
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h S
    let Y := fun τ=>degreeGateParameterClampedHit (M τ) h S
    let a := fun (e : CutEdge g) (q τ : CutFace T)=>if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0
    (∀ s∈Set.Icc 0 S,‖exp ((-s) • A)‖≤K) →
    (∀ i,|((C.offers i).card:ℝ)/h-1|≤ζ ∧ ((C.offers i).card:ℝ)≤2*h) →
    (∀ s∈Set.Icc 0 S,∀ e q,q∈C.offers e →
      |(∑ τ,C.degreeGateZeroSecondCandidate (Z τ s) (Y τ s) e q (a e q τ))+4*s+4*s^2|≤1400*K^9*ζ) →
    ∀ e, |(∑ τ,(Z τ S e).dd 0)+2*S^2|≤3000*K^11*ζ := by
  intro C A Z Y a hOp hRow hCan e
  have hK0 : 0≤K := zero_le_one.trans hK
  have hζ0 : 0≤ζ := (one_div_pos.mpr hh).le.trans hζ
  have hRow' (e : CutEdge g) : ((C.offers e).card:ℝ)/h≤2 ∧ |((C.offers e).card:ℝ)/h-1|≤ζ :=
    ⟨(div_le_iff₀ hh).mpr (hRow e).2,(hRow e).1⟩
  have H := degree_gate_signed_zero_physical_second_profile g T hw M hM h S K 2 ζ (1400*K^9*ζ)
    hh hS hCut hK0 (by norm_num) hζ0 (by positivity) hOp hRow' hCan e
  exact H.trans (degree_gate_late_second_numbers h S K ζ hh hS hSK hK hζ).2.2

theorem degree_gate_physical_root_incidence_weight (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (τ : CutFace T) :
    (if τ∈(physicalCatalog g T hw).offers e then (1:ℝ) else 0)=degreeGateIncWeight τ.1 e.1 := by
  have h : τ∈(physicalCatalog g T hw).offers e ↔ e.1∈τ.1.edges :=
    (mem_physicalCatalog g T hw τ e).trans mem_faceEdges
  unfold degreeGateIncWeight
  by_cases H : e.1∈τ.1.edges
  · rw [ite_eq_left (h.mpr H),ite_eq_left H]
  · rw [ite_eq_right (fun J=>H (h.mp J)),ite_eq_right H]

end
end JSP960.BookPrivateCavity

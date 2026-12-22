module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostZeroSignedEndpoint
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalWindowCoherent
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

/-- Pointwise signed profiles on the physical coherent private tape. -/
structure DegreeGateLateSiteBox (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (Z : CutFace T→CutEdge g→DegreeGateParameterJet) (Y : CutFace T→CutEdge g→CutFace T→DegreeGateParameterJet)
    (h s K ζ : ℝ) where
  ordinaryLog : ∀ τ e, |(Z τ e).d 0|≤K/h
  mixedLog : ∀ e,(∑ τ,|(Z τ e).d 0|)≤K*h ∧ (∑ τ,|(Z τ e).dd 0|)≤K
  hit : ∀ i q,q∈(physicalCatalog g T hw).offers i→
     (∑ τ,|(Y τ i q).d 0|)≤K ∧ (∑ τ,|(Y τ i q).dd 0|)≤K/h ∧
     ∀ τ, |(Y τ i q).v 0|≤K*ζ ∧ (Y τ i q).v 0≤1/2 ∧ |(Y τ i q).d 0|≤K/h ∧
     |(Y τ i q).dd 0|≤K/h ∧ |(Y τ i q).d 0+(s/h)*(if degreeGateAttenuated i.1 q.1 τ.1 then 1 else 0)|≤(K/h)*(K*ζ)
  exp : ∀ e q,q∈(physicalCatalog g T hw).offers e→∀ τ,
     |Real.exp (((physicalCatalog g T hw).degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v 0)|≤2 ∧
     |Real.exp (((physicalCatalog g T hw).degreeGateParameterFaceExponent (Z τ) (Y τ) e q).v 0)-1|≤K*ζ
  covariance : ∀ i j,|(∑ τ,(Z τ i).d 0*(Z τ j).d 0)-(if i=j then 2*s^2 else 0)|≤100*K^9*ζ
  restriction : ∀ i j,(i=j ∨ (i≠j ∧ ∃ q : CutFace T,i.1∈q.1.edges ∧ j.1∈q.1.edges)) →
      |(∑ τ,(Z τ i).d 0*degreeGateIncWeight τ.1 j.1)-(if i=j then 0 else s)|≤42*K^5*ζ

set_option maxHeartbeats 950000 in
theorem degree_gate_physical_zero_signed_family (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (h K ζ : ℝ) (hh : 1≤h) (hK : 1≤K) (hζ : 1/h≤ζ) :
    let C := physicalCatalog g T hw
    let A := degreeGatePhysicalC g T hw h
    let H := degreeGateNormHorizon h
    let Z := fun τ s=>C.degreeGateParameterClampedLog (M τ) h s s
    let Y := fun τ s=>degreeGateParameterClampedHit (M τ) h s s
    H≤K→
    (∀ s∈Set.Icc 0 H,‖exp ((-s) • A)‖≤K) →
    (∀ i,|((C.offers i).card:ℝ)/h-1|≤ζ ∧ ((C.offers i).card:ℝ)≤2*h) →
    (∀ s∈Set.Ico 0 H,DegreeGateLateSiteBox g T hw (fun τ=>Z τ s) (fun τ=>Y τ s) h s K ζ) →
    ∀ s∈Set.Ioo 0 H,∀ e,
      |(∑ τ,(Z τ s e).dd 0)+2*s^2|≤3000*K^11*ζ ∧
      |(∑ τ,((Z τ s e).d 0)^2)-2*s^2|≤100*K^9*ζ ∧
      |∑ τ,(if τ∈C.offers e then (1:ℝ) else 0)*(Z τ s e).d 0|≤42*K^5*ζ := by
  intro C A H Z Y hHK hOp hRow hBox s hs e
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hAt := hBox s ⟨hs.1.le,hs.2⟩
  refine ⟨?_,?_,?_⟩
  · refine degree_gate_physical_zero_signed_endpoint g T hw M hM h s K ζ hh0 hs.1.le hs.2
      (hs.2.le.trans hHK) hK hζ (fun t ht=>hOp t ⟨ht.1,ht.2.trans hs.2.le⟩) hRow ?_ e
    intro t ht i q hq
    have hBox' := hBox t ⟨ht.1,ht.2.trans_lt hs.2⟩
    have Hpack := degree_gate_physical_late_second_packet g T hw (fun τ=>Z τ t) (fun τ=>Y τ t)
      h t K ζ hh ht.1 (ht.2.trans (hs.2.le.trans hHK)) hK hζ hRow hBox'.ordinaryLog hBox'.mixedLog
      hBox'.hit hBox'.exp hBox'.covariance hBox'.restriction i q hq
    have hl (τ : CutFace T) :
        C.degreeGateParameterClampedLog (M τ) h s t=Z τ t :=
      funext (degree_gate_parameter_log_coherent C (M τ) h s t ht)
    have hy (τ : CutFace T) :
        degreeGateParameterClampedHit (M τ) h s t=Y τ t :=
      funext (fun i=>funext (degree_gate_parameter_hit_coherent (M τ) h s t ht i))
    change |(∑ τ,C.degreeGateZeroSecondCandidate (C.degreeGateParameterClampedLog (M τ) h s t)
      (degreeGateParameterClampedHit (M τ) h s t) i q (if degreeGateAttenuated i.val q.val τ.val then 1 else 0))+
      4*t+4*t^2|≤1400*K^9*ζ
    simp_rw [hl,hy]
    exact Hpack
  · have Hcov := hAt.covariance e e
    rw [ite_eq_left rfl] at Hcov
    simpa only [pow_two] using Hcov
  · have Hres := hAt.restriction e e (Or.inl rfl)
    rw [ite_eq_left rfl,sub_zero] at Hres
    have hEq : (∑ τ,(if τ∈C.offers e then (1:ℝ) else 0)*(Z τ s e).d 0) =
        ∑ τ,(Z τ s e).d 0*degreeGateIncWeight τ.1 e.1 := by
      apply sum_congr rfl
      intro τ _
      rw [show (if τ∈C.offers e then (1:ℝ) else 0)=degreeGateIncWeight τ.1 e.1 from
        degree_gate_physical_root_incidence_weight g T hw e τ,mul_comm]
    rw [hEq]
    exact Hres

end
end JSP960.BookPrivateCavity

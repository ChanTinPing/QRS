module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalJumpActual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOnePhysicalFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOneNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Topology BigOperators Classical
noncomputable section

set_option maxHeartbeats 900000 in
theorem degree_gate_actual_removal_jump_numeric (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (A : Finset Offer) (g : Graph) (base : Offer) (hG : g.Nodup)
    (hCanon : ∀ e∈g,canonicalEdge e.1 e.2=e)
    (h Ξ P R B D U : ℝ) (hh : 1≤h) (hΞ : 0≤Ξ) (hP : 1≤P)
    (hR : 0≤R) (hRh : R≤2*h) (hB : 0≤B) (hBP : B≤P) (hD : 0≤D) (hU : 0≤U) (hUP : U≤P/h)
    (hH : degreeGateNormHorizon h≤P) (hSmall : 6*P^2*D+177*P^5/h≤1/2) :
    let T := liveProposals A g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    let H := degreeGateNormHorizon h
    (∀ s∈Icc 0 H,‖exp ((-s) • degreeGatePhysicalC g T hw h)‖≤P)→
    (∀ e : CutEdge g,((C.offers e).card:ℝ)≤R)→
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M)→
    (∀ S∈Ioo 0 H,∀ s∈Icc 0 S,∀ a∈Icc (0:ℝ) 1,∀ e,
      Real.exp ((C.degreeGateParameterClampedLog M h S s e).v a)≤Ξ)→
    (∀ S∈Ioo 0 H,∀ s∈Icc 0 S,∀ a∈Icc (0:ℝ) 1,∀ e : CutEdge g,e.1∈τ.1.edges→
      |(C.degreeGateParameterClampedLog M h S s e).d a|≤U)→
    (∀ S∈Ioo 0 H,∀ s∈Icc 0 S,∀ a∈Icc (0:ℝ) 1,∀ i : C.GateMark,
      (degreeGateParameterClampedHit M h S s i.1.1 i.1.2).v a≤1/2)→
    (∀ S∈Ioo 0 H,∀ s∈Icc 0 S,∀ a∈Icc (0:ℝ) 1,∀ i : C.GateMark,
      let Z := C.degreeGateParameterClampedLog M h S s
      let Y := degreeGateParameterClampedHit M h S s
      let f := Real.exp ((C.degreeGateParameterFaceExponent Z Y i.1.1 i.1.2).v a)
      let b := Real.exp ((C.degreeGateParameterBranchExponent Z Y i.1.1 i.1.2).v a)
      |f|≤B ∧ |f-1|≤D ∧ |b|≤B)→
    (∑ e∈g.toFinset,|degreeGatePhysicalRootPay μ e.1 e.2 base A (removeOffer g τ.1)-
      degreeGatePhysicalRootPay μ e.1 e.2 base A g|)≤Real.exp (-H)*(Ξ*(732*P^5+3)) := by
  intro T hw C H hOp hRow τ M hM hBase hSpecial hY hCoeff
  have hPos : 0<h := by linarith
  refine degree_gate_actual_removal_root_pay_jump μ A g base hG hCanon h Ξ (732*P^5) hPos hΞ τ M hM
    (fun s hs a ha e=>hBase s hs s ⟨hs.1.le,le_rfl⟩ a ha e) ?_
  intro s hs a ha
  have hN := degree_gate_physical_one_numeric_budget h P s R B D U hh hP hs.1.le (hs.2.le.trans hH)
    hR hRh hB hBP hD hU hUP hSmall
  have HF := degree_gate_physical_fixed_gate_one_flow g T hw τ M hM h s a P R B D U hPos hs.1.le hs.2 ha
    (by linarith) hR hB hD (fun t ht=>hOp t ⟨ht.1,ht.2.trans hs.2.le⟩) hRow
    (fun t ht=>hSpecial s hs t ht a ha) (fun t ht=>hY s hs t ht a ha)
    (fun t ht=>hCoeff s hs t ht a ha) hN.1 hN.2.1 s ⟨hs.1.le,le_rfl⟩
  exact HF.trans hN.2.2

end
end JSP960.BookPrivateCavity

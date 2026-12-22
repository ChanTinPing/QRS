module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalJumpBound
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Topology BigOperators Classical
noncomputable section

theorem degree_gate_physical_root_gate_total (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T) :
    (∑ e : CutEdge g,if τ∈(physicalCatalog g T hw).offers e then (1:ℝ) else 0)=3 := by
  rw [univ_eq_attach]
  have hNo (e : CutEdge g) : τ∈(physicalCatalog g T hw).offers e ↔ e.1∈τ.1.edges :=
    (mem_physicalCatalog g T hw τ e).trans mem_faceEdges
  simp_rw [hNo]
  rw [sum_attach g.toFinset (fun e=>if e∈τ.1.edges then (1:ℝ) else 0),←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hF : (g.toFinset.filter fun e=>e∈τ.1.edges)=τ.1.edges.toFinset := by
    ext e
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun he=>⟨eligible_iff_edges.mp (hw τ.1 τ.2) e he,he⟩⟩
  rw [hF,degree_gate_offer_card]
  norm_num

set_option maxHeartbeats 650000 in
theorem degree_gate_actual_removal_root_pay_jump (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (A : Finset Offer) (g : Graph) (base : Offer) (hG : g.Nodup)
    (hCanon : ∀ e∈g,canonicalEdge e.1 e.2=e)
    (h Ξ L : ℝ) (hh : 0<h) (hΞ : 0≤Ξ) :
    let T := liveProposals A g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M)→
    (∀ s∈Ioo 0 (degreeGateNormHorizon h),∀ a∈Icc (0:ℝ) 1,∀ e,
      Real.exp ((C.degreeGateParameterClampedLog M h s s e).v a)≤Ξ)→
    (∀ s∈Ioo 0 (degreeGateNormHorizon h),∀ a∈Icc (0:ℝ) 1,
      ∑ e,|(C.degreeGateParameterClampedLog M h s s e).d a|≤L)→
    (∑ e∈g.toFinset,|degreeGatePhysicalRootPay μ e.1 e.2 base A (removeOffer g τ.1)-
      degreeGatePhysicalRootPay μ e.1 e.2 base A g|)≤
        Real.exp (-(degreeGateNormHorizon h))*(Ξ*(L+3)) := by
  intro T hw C τ M hM hBase hLog
  have hK := degree_gate_physical_root_gate_total g T hw τ
  have H := degree_gate_native_tape_root_jump_budget C τ M hM h Ξ L 3 hh hΞ hK.le hBase hLog
  change (∑ e : CutEdge g,
    |(C.degreeGateNativeTapeJet τ M e (degreeGateTime h (degreeGateNormHorizon h))).v 1-
     (C.degreeGateNativeTapeJet τ M e (degreeGateTime h (degreeGateNormHorizon h))).v 0|)≤_ at H
  rw [degree_gate_normal_time_final h hh] at H
  have he (e : CutEdge g) :
      |(C.degreeGateNativeTapeJet τ M e 1).v 1-(C.degreeGateNativeTapeJet τ M e 1).v 0|=
      |degreeGatePhysicalRootPay μ e.1.1 e.1.2 base A (removeOffer g τ.1)-
        degreeGatePhysicalRootPay μ e.1.1 e.1.2 base A g| := by
    have hc := hCanon e.1 (List.mem_toFinset.mp e.2)
    have hMem : canonicalEdge e.1.1 e.1.2∈g := hc.symm ▸ List.mem_toFinset.mp e.2
    have F := degree_gate_native_tape_physical_endpoints μ A e.1.1 e.1.2 g base hG hMem τ M hM
    let e' : CutEdge g:=⟨canonicalEdge e.1.1 e.1.2,List.mem_toFinset.mpr hMem⟩
    change (C.degreeGateNativeTapeJet τ M e' 1).v 0=_ ∧ (C.degreeGateNativeTapeJet τ M e' 1).v 1=_ at F
    have hEq : e'=e := Subtype.ext hc
    rw [hEq] at F
    rw [F.1,F.2]
  simp_rw [he] at H
  rw [univ_eq_attach,sum_attach g.toFinset (fun e=>|degreeGatePhysicalRootPay μ e.1 e.2 base A (removeOffer g τ.1)-
      degreeGatePhysicalRootPay μ e.1 e.2 base A g|)] at H
  exact H

end
end JSP960.BookPrivateCavity

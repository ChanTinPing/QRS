module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalJumpBound
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineActual
public import TerminalDegreeNativeMovingStripeFeasible
@[expose] public section

/-! Pass the normalized log baseline to the literal private endpoint
probability; this controls the uncentered mass, not only differences. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Set Filter Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 900000 in
theorem degree_gate_physical_root_pay_close_of_log
    (A : Finset Offer) (g : Graph) (base : Offer) (hG : g.Nodup)
    (hc : ∀ e∈g,canonicalEdge e.1 e.2=e) (h B : ℝ) (hh : 0<h) (hB : B≤1) :
    let T := liveProposals A g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
    (∀ s ∈ Ioo 0 (degreeGateNormHorizon h),∀ e,
      |(C.degreeGateParameterClampedLog M h s s e).v 0|≤B) →
    ∀ e∈g.toFinset,
      |degreeGatePhysicalRootPay clockMeasure e.1 e.2 base A g-degreeGateModelQ h 1|
          ≤Real.exp (-(degreeGateNormHorizon h))*(2*B) := by
  intro T hw C τ M hM hLog a ha
  let H := degreeGateNormHorizon h
  let e : CutEdge g := ⟨a,ha⟩
  let f (s : ℝ) := (C.degreeGateNativeTapeJet τ M e (degreeGateTime h s)).v 0
  let w (s : ℝ) := Real.exp (-s)
  have hOne (s : ℝ) (hs : s∈Ioo 0 H) : |f s-w s|≤w s*(2*B) := by
    let Z := C.degreeGateParameterClampedLog M h s s e
    have hZ : |Z.v 0|≤B := hLog s hs e
    have hVal : f s=(degreeGateSignedRootJet (if τ∈C.offers e then 1 else 0) s Z).v 0 :=
      (degree_gate_native_tape_jet_is_normalized_exp C τ M hM e h s s hh hs.1.le hs.2
        ⟨hs.1.le,le_rfl⟩).1 (by norm_num)
    have hExp : |Real.exp (Z.v 0)-1|≤2*B :=
      (Real.abs_exp_sub_one_le (hZ.trans hB)).trans (mul_le_mul_of_nonneg_left hZ (by norm_num))
    rw [hVal]
    have hR : (degreeGateSignedRootJet (if τ∈C.offers e then 1 else 0) s Z).v 0=
        w s*Real.exp (Z.v 0) := by
      simp [degreeGateSignedRootJet,DegreeGateParameterJet.const,DegreeGateParameterJet.mul,
        degreeGateParameterAffineExp,DegreeGateParameterJet.affine,DegreeGateParameterJet.exp,Real.exp_add,w]
    rw [hR,←mul_sub_one,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)
  have hf : Continuous f := by
    exact (degree_gate_native_tape_jet_joint C τ M e).1.comp (continuous_const.prodMk (by fun_prop))
  have hw' : Continuous w := Real.continuous_exp.comp continuous_id.neg
  have hClosed : IsClosed {s | |f s-w s|≤w s*(2*B)} :=
    isClosed_le (hf.sub hw').abs (hw'.mul continuous_const)
  have hH : 0<H := by unfold H degreeGateNormHorizon; exact div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hcl : H∈closure (Ioo 0 H) := by rw [closure_Ioo hH.ne]; exact ⟨hH.le,le_rfl⟩
  have hhEnd : |f H-w H|≤w H*(2*B) := closure_minimal (fun s hs=>hOne s hs) hClosed hcl
  have hAe : canonicalEdge a.1 a.2 = a := hc a (List.mem_toFinset.mp ha)
  have hMem : canonicalEdge a.1 a.2 ∈ g := hAe.symm ▸ List.mem_toFinset.mp ha
  have hEnd := (degree_gate_native_tape_physical_endpoints clockMeasure A a.1 a.2 g base hG hMem τ M hM).1
  let e' : CutEdge g := ⟨canonicalEdge a.1 a.2,List.mem_toFinset.mpr hMem⟩
  change (C.degreeGateNativeTapeJet τ M e' 1).v 0=_ at hEnd
  rw [show e'=e from Subtype.ext hAe] at hEnd
  have hT : degreeGateTime h H=1 := degree_gate_normal_time_final h hh
  have hfEnd : f H=degreeGatePhysicalRootPay clockMeasure a.1 a.2 base A g := by unfold f; rwa [hT]
  have hW : w H=degreeGateModelQ h 1 := by simp [w,H,degreeGateNormHorizon,degreeGateModelQ]
  rw [hfEnd,hW] at hhEnd
  simpa [degreeGateModelQ,degreeGateNormHorizon] using hhEnd

#print axioms degree_gate_physical_root_pay_close_of_log
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


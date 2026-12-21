module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedBaselineBounds
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology ENNReal BigOperators
noncomputable section

set_option maxHeartbeats 700000 in
theorem degree_gate_signed_physical_baseline (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a h S r δ B P : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hr : 0<r) (hr' : r≤1/4) (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let R := degreeGateNormHorizon h
    let η := degreeGateCavityError h R r δ B P
    let ρ := 8*R/h
    (∀ s∈Icc 0 R,‖exp ℝ ((-s) • A)‖≤P)→
    (∀ e,((C.offers e).card:ℝ)/h≤B)→(∀ e,|1-((C.offers e).card:ℝ)/h|≤δ)→
    η<r→0≤η→2*η+6*ρ≤1/2→
    (∀ s∈Icc 0 S,∀ e,|(Z s e).v a|≤η) ∧
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→
      (0≤(Y s e q).v a ∧ |(Y s e q).v a|≤ρ ∧ (Y s e q).v a≤1/2) ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v a)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v a)-1|≤4*η+12*ρ ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v a)|≤2 ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v a)-1|≤4*η+8*ρ) := by
  intro C H A Z Y R η ρ hOp hCount hRow hSmall hη hMarg
  have hReal : ENNReal.ofReal a≤1 := by simpa using ENNReal.ofReal_le_ofReal ha.2
  letI : Fact (ENNReal.ofReal a≤1) := ⟨hReal⟩
  have hCard (e : CutEdge g) : ((C.offers e).card:ℝ)≤Fintype.card (CutFace T) := by
    exact_mod_cast Finset.card_le_univ _
  obtain ⟨K,hK⟩ := degree_gate_depth_map_limit C τ (.ofReal a) (B:=Fintype.card (CutFace T)) (by positivity) hCard
  have hFew := degree_gate_physical_incidence_sparse g T hw τ (.ofReal a)
  have hClosed := degree_gate_true_closed_window C H τ (.ofReal a) (by positivity) hCard K hK
    hh hr hr' hδ hB hP hFew hOp hCount hRow hSmall
  have hHit := degree_gate_true_closed_sharp_hits C H τ (.ofReal a) (by positivity) hCard K hK
    hh hr hr' hδ hB hP hFew hOp hCount hRow hSmall
  have hρ : 0≤ρ := by dsimp [ρ]; exact div_nonneg (mul_nonneg (by norm_num) (hS.trans hCut.le)) hh.le
  have hρhalf : ρ≤1/2 := by linarith
  have hY (s : ℝ) (hs : s∈Icc 0 S) (e : CutEdge g) (q : CutFace T) (hq : q∈C.offers e) :
      0≤(Y s e q).v a ∧ |(Y s e q).v a|≤ρ ∧ (Y s e q).v a≤1/2 := by
    have hs' : s∈Icc 0 R := ⟨hs.1,hs.2.trans hCut.le⟩
    have hEq := degree_gate_parameter_native_clamped_hit C τ M hM a ha K hK h S hh hS hCut s e q
    rw [degree_gate_windowClamp_eq hs] at hEq
    change (Y s e q).v a=_ at hEq
    rw [hEq]
    have hf := hHit s hs' ⟨(e,q),hq⟩
    have hb := hf.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs'.2 (by norm_num)) hh.le)
    exact ⟨hf.1,by rw [abs_of_nonneg hf.1]; exact hb,hb.trans hρhalf⟩
  have hZ (s : ℝ) (hs : s∈Icc 0 S) (e : CutEdge g) : |(Z s e).v a|≤η := by
    have hs' : s∈Icc 0 R := ⟨hs.1,hs.2.trans hCut.le⟩
    have hEq := degree_gate_parameter_native_clamped_log C τ M hM a ha K hK h S hh hS hCut s e
    rw [degree_gate_windowClamp_eq hs] at hEq
    change (Z s e).v a=_ at hEq
    rw [hEq]
    let W := degreeGateRegularProduct (C.offers e) (degreeGateNormalHit K h e) s
    have hW : 0<W := by
      unfold W degreeGateRegularProduct
      apply prod_pos
      intro q hq
      have hf := hHit s hs' ⟨(e,q),hq⟩
      have hb := hf.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs'.2 (by norm_num)) hh.le)
      linarith [hb.trans hρhalf]
    have hExp : Real.exp (C.degreeGateNormalLog K h e s)=Real.exp s*W := by
      change Real.exp (s+Real.log W)=Real.exp s*W
      rw [Real.exp_add,Real.exp_log hW]
    have hF := hClosed.2 s hs' e
    exact abs_le.mpr ⟨Real.exp_le_exp.mp (hExp ▸ hF.1),Real.exp_le_exp.mp (hExp ▸ hF.2)⟩
  refine ⟨hZ,?_⟩
  intro s hs e q hq
  exact ⟨hY s hs e q hq,
    degree_gate_signed_baseline_exponents C (Z s) (Y s) e q a η ρ hρ hη hMarg (hZ s hs)
      (fun i hi=>by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl
        · exact (hY s hs _ q hq).2.1
        · exact (hY s hs _ q (H e q hq).1).2.1
        · exact (hY s hs _ q (H e q hq).2).2.1)⟩

end
end JSP960.BookPrivateCavity

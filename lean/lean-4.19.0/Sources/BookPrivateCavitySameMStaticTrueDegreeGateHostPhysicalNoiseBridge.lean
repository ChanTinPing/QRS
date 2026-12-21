module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstActual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalJumpNumeric
public import BookPrivateCavitySameMStaticTrueDegreeGateHostInverseRootModel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem degree_gate_physical_noise_from_normalized_baseline
    (A : Finset Offer) (g : Graph) (hG : g.Nodup) (hCanon : ∀ e∈g,canonicalEdge e.1 e.2=e)
    (h X D : ℝ) (hh : 1≤h) (hX : 1≤X) (hD : 0≤D) :
    let R := degreeGateNormHorizon h
    let P := 300*X^3
    let T := liveProposals A g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    R≤X→6*P^2*D+177*P^5/h≤1/2→
    (∀ s∈Set.Icc 0 R,‖exp ℝ ((-s) • degreeGatePhysicalC g T hw h)‖≤X)→
    (∀ e : CutEdge g,((C.offers e).card:ℝ)≤2*h)→
    (∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
      Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
      ∀ S∈Set.Ioo 0 R,∀ s∈Set.Icc 0 S,∀ b∈Set.Icc (0:ℝ) 1,
      let Z := C.degreeGateParameterClampedLog M h S s
      let Y := degreeGateParameterClampedHit M h S s
      (∀ e,Real.exp ((Z e).v b)≤Real.exp 1) ∧
      (∀ e q,q∈C.offers e →
        (Y e q).v b≤1/2 ∧
        |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v b)|≤2 ∧
        |Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v b)-1|≤D ∧
        |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v b)|≤2)) →
    (∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
      Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
      ∀ S∈Set.Ioo 0 R,∀ s∈Set.Icc 0 S,∀ b∈Set.Icc (0:ℝ) 1,∀ e : CutEdge g,
      |(C.degreeGateParameterClampedLog M h S s e).d b|≤P/h) →
    ∀ base : Offer,∀ t∈T,
      (∑ e∈g.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base A (removeOffer g t)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base A g|)
      ≤(√h)⁻¹*(Real.exp 1*(732*P^5+3)) := by
  intro R P T hw C hR hSmall' hOp hCount hBase hDeriv base t ht
  have hx0 : 0≤X := zero_le_one.trans hX
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hX3 : X≤X^3 := by simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤3 by norm_num)
  have hXP : X≤P := by change X≤300*X^3; nlinarith only [hX3,hx0]
  have hP1 : 1≤P := hX.trans hXP
  have hB : (2:ℝ)≤P := by change 2≤300*X^3; nlinarith only [hX3,hX]
  let τ : CutFace T := ⟨t,ht⟩
  obtain ⟨M,hM⟩ := degree_gate_parameter_vector_limit C τ
  have hQ : Real.exp (-R)≤(√h)⁻¹ := by
    simpa only [R,degreeGateNormHorizon,degreeGateModelQ,mul_one] using
      (degree_gate_model_q_le_inverse_sqrt hh0)
  have hCoeff : 0≤Real.exp 1*(732*P^5+3) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hQ hCoeff)
  have hSop (s : ℝ) (hs : s∈Set.Icc 0 R) :
      ‖exp ℝ ((-s) • degreeGatePhysicalC g T hw h)‖≤P := (hOp s hs).trans hXP
  have hRadius : 0≤2*h := mul_nonneg (by norm_num) hh0.le
  have hPdiv : 0≤P/h := div_nonneg (zero_le_one.trans hP1) hh0.le
  exact degree_gate_actual_removal_jump_numeric clockMeasure A g base hG hCanon h
    (Real.exp 1) P (2*h) 2 D (P/h) hh (Real.exp_nonneg _) hP1 hRadius le_rfl
    (by norm_num) hB hD hPdiv le_rfl (hR.trans hXP) hSmall'
    hSop hCount τ M hM
    (fun S hs u hu b hb e=>(hBase τ M hM S hs u hu b hb).1 e)
    (fun S hs u hu b hb e _=>hDeriv τ M hM S hs u hu b hb e)
    (fun S hs u hu b hb q=>((hBase τ M hM S hs u hu b hb).2 q.1.1 q.1.2 q.2).1)
    (fun S hs u hu b hb q=>((hBase τ M hM S hs u hu b hb).2 q.1.1 q.1.2 q.2).2)

set_option maxHeartbeats 1500000 in
theorem degree_gate_one_physical_noise_first_log (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a h S X D : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) (hh : 0<h) (hS : 0≤S)
    (hCut : S<degreeGateNormHorizon h) (hX : 1≤X) (hSX : S≤X) (hD : 0≤D)
    (hMh : 300*X^3≤h) (hSmall : X*S*(4*D+6/h+192*S/h)≤1/2) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    (∀ s∈Set.Icc 0 S,‖exp ℝ ((-s) • degreeGatePhysicalC g T hw h)‖≤X)→
    (∀ e : CutEdge g,((C.offers e).card:ℝ)≤2*h)→
    (∀ s∈Set.Icc 0 S,∀ e q,q∈C.offers e→(Y s e q).v a≤1/2)→
    (∀ s∈Set.Icc 0 S,∀ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v a)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v a)|≤2)→
    ∀ s∈Set.Icc 0 S,∀ e,|(Z s e).d a|≤300*X^3/h := by
  intro C Z Y hOp hRows hHalf hBase
  have hX0 : 0≤X := zero_le_one.trans hX
  have hX3 : X≤X^3 := by simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤3 by norm_num)
  have hY : S*(4*(2:ℝ)/h)≤1/2 := by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hh).mpr (by linarith only [hMh,hSX,hX3,hS])
  have hSm : X*S*(2*(2*D+3/h)+2*(6*2*2)*S*(2*2/h))≤1/2 := by
    convert hSmall using 1
    ring
  have hCount (e : CutEdge g) : ((C.offers e).card:ℝ)/h≤2 := (div_le_iff₀ hh).mpr (hRows e)
  have hf := degree_gate_signed_physical_first_ordinary g T hw τ M hM a h S X 2 D 2 ha hh hS hCut
    hX0 (by norm_num) hD (by norm_num) hOp hCount hHalf hBase hY hSm
  let U := 2*X*S*(3*(2:ℝ)/h+2*(6*2*2)*S*(2/h))
  have hU : U≤300*X^3/h := by
    have H : U=2*X*S*(6+96*S)/h := by unfold U; ring
    rw [H]
    apply div_le_div_of_nonneg_right _ hh.le
    have h1 := mul_le_mul_of_nonneg_right hSX hX0
    have h2 := mul_le_mul hSX hSX hS hX0
    have h3 := mul_le_mul_of_nonneg_left h2 hX0
    nlinarith only [h1,h3,mul_nonneg hX0 (sub_nonneg.mpr hX),sq_nonneg X,
      mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hX)]
  intro s hs e
  exact (hf.1 s hs e).trans hU

#print axioms degree_gate_physical_noise_from_normalized_baseline
#print axioms degree_gate_one_physical_noise_first_log

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


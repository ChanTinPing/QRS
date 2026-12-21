module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSecondProfile
public import TerminalDegreeNativeThirdJetEnvelope
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1100000 in
theorem degree_gate_physical_third_profiles (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (a h S X D P : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) (hh : 1≤h) (hS : 0≤S)
    (hCut : S<degreeGateNormHorizon h) (hX : 1≤X) (hSX : S≤X) (hD : 0≤D)
    (hMh : 300*X^3≤h) (hSmall : X*S*(4*D+6/h+192*S/h)≤1/2)
    (hP : 10000*X^4≤P) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h S
    let Y := fun τ=>degreeGateParameterClampedHit (M τ) h S
    let B := 100000*P^6
    let K := 200000*P^3*B
    let J := nativeThirdJetF P
    let L := nativeThirdJetF2 P
    (∀ s∈Set.Icc 0 S,‖exp ℝ ((-s) • A)‖≤X)→
    (∀ e,((C.offers e).card:ℝ)/h≤2)→
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→(Y τ s e q).v a≤1/2)→
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v a)|≤2)→
    (∀ s∈Set.Icc 0 S,∀ τ e,|(Z τ s e).d a|≤P/h ∧ |(Z τ s e).dd a|≤B/h^2 ∧ |(Z τ s e).ddd a|≤J/h^3) ∧
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→|(Y τ s e q).d a|≤P/h ∧ |(Y τ s e q).dd a|≤B/h^2 ∧ |(Y τ s e q).ddd a|≤J/h^3) ∧
    (∀ s∈Set.Icc 0 S,∀ e,(∑ τ,|(Z τ s e).d a|)≤P*h ∧ (∑ τ,|(Z τ s e).dd a|)≤K ∧ (∑ τ,|(Z τ s e).ddd a|)≤L/h) ∧
    (∀ s∈Set.Icc 0 S,∀ e q,q∈C.offers e→(∑ τ,|(Y τ s e q).d a|)≤P ∧ (∑ τ,|(Y τ s e q).dd a|)≤K/h ∧ (∑ τ,|(Y τ s e q).ddd a|)≤L/h^2) := by
  intro C H A Z Y B K J L hOp hCount hHalf hBase
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hxPow (i : ℕ) (hi : i≤4) : X^i≤X^4 := pow_le_pow_right₀ hX hi
  have hx4 : 0≤X^4 := pow_nonneg hX0.le 4
  have hXP : X≤P := by nlinarith only [hxPow 1 (by decide),hP,hx4]
  have hP1 := hX.trans hXP
  have hP0 : 0≤P := zero_le_one.trans hP1
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hK0 : 0≤K := by dsimp [K]; positivity
  have hJ0 : 0≤J := by unfold J nativeThirdJetF nativeThirdJetQ; positivity
  have hF := degree_gate_physical_second_profiles g T hw M hM a h S X D P ha hh hS hCut hX hSX hD
    hMh hSmall hP hOp hCount hHalf hBase
  have hYsm : S*(4*(2:ℝ)/h)≤1/2 := by
    have hX3 : X≤X^3 := pow_le_pow_right₀ hX (show (1:ℕ)≤3 by decide) |>.trans_eq' (pow_one X).symm
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hh0).mpr (by linarith only [hMh,hSX,hX3,hS])
  have hSm1 : X*S*(2*(2*D+3/h)+2*(6*2*2)*S*(2*2/h))≤1/2 := by convert hSmall using 1; ring
  have hSm2 : X*S*(2*2*D+2*(6*2*2)*S*(2*2/h))≤1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hX0.le hS)) hSm1
    linarith only [div_nonneg (by norm_num : (0:ℝ)≤3) hh0.le]
  have hNum := native_third_ordinary_envelope P h X S hP1 hh hS hSX hXP
  have hNumM := native_third_mixed_envelope P h a X S hP1 hh ha.1 ha.2 hS hSX hXP
  have hOrd (τ : CutFace T) := degree_gate_signed_physical_third_ordinary g T hw τ (M τ) (hM τ) a h S X 2 D 2
    ha hh0 hS (P/h) (P/h) (B/h^2) (B/h^2) (by positivity) (by positivity)
    (by positivity) (by positivity) hCut hX0.le (by norm_num) hD (by norm_num)
    hOp hCount (fun s hs e q hq=>hHalf s hs τ e q hq)
    (fun s hs e q hq=>hBase s hs τ e q hq) (fun s hs e=>hF.1 s hs τ e)
    (fun s hs e q hq=>hF.2.1 s hs τ e q hq) hYsm hSm1
  have hd1 (s : ℝ) (hs : s∈Set.Icc 0 S) (τ : CutFace T) (e : CutEdge g) : |(Z τ s e).ddd a|≤J/h^3 :=
    ((hOrd τ).1 s hs e).trans (by convert hNum.1 using 1; unfold nativeThirdOrdinaryF nativeThirdOrdinaryZ nativeThirdJetQ B; ring)
  have hd2 (s : ℝ) (hs : s∈Set.Icc 0 S) (τ : CutFace T) (e : CutEdge g) (q : CutFace T)
      (hq : q∈C.offers e) : |(Y τ s e q).ddd a|≤J/h^3 :=
    ((hOrd τ).2 s hs e q hq).trans (by convert hNum.2 using 1; unfold nativeThirdOrdinaryF nativeThirdOrdinaryZ nativeThirdJetQ B; ring)
  have hMix := degree_gate_signed_physical_third_mixed g T hw M hM a h S X 2 D 2 (P/h) (P/h) (B/h^2) (B/h^2)
    (J/h^3) (J/h^3) (P*h) P K (K/h) ha hh0 hS hCut hX0.le (by norm_num) hD (by norm_num) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hP0 hK0 (by positivity) hOp hCount hHalf hBase
    (fun s hs τ e=>⟨(hF.1 s hs τ e).1,(hF.1 s hs τ e).2,hd1 s hs τ e⟩)
    (fun s hs τ e q hq=>⟨(hF.2.1 s hs τ e q hq).1,(hF.2.1 s hs τ e q hq).2,hd2 s hs τ e q hq⟩)
    hF.2.2.1 hF.2.2.2 hYsm hSm2
  refine ⟨fun s hs τ e=>⟨(hF.1 s hs τ e).1,(hF.1 s hs τ e).2,hd1 s hs τ e⟩,
    fun s hs τ e q hq=>⟨(hF.2.1 s hs τ e q hq).1,(hF.2.1 s hs τ e q hq).2,hd2 s hs τ e q hq⟩,?_,?_⟩
  · intro s hs e
    refine ⟨(hF.2.2.1 s hs e).1,(hF.2.2.1 s hs e).2, (hMix.1 s hs e).trans ?_⟩
    convert hNumM.1 using 1; unfold nativeThirdMixedF nativeThirdMixedZ nativeThirdJetC nativeThirdJetQ B K; ring
  · intro s hs e q hq
    refine ⟨(hF.2.2.2 s hs e q hq).1,(hF.2.2.2 s hs e q hq).2, (hMix.2 s hs e q hq).trans ?_⟩
    convert hNumM.2 using 1; unfold nativeThirdMixedF nativeThirdMixedZ nativeThirdJetC nativeThirdJetQ B K; ring

end
end JSP960.BookPrivateCavity

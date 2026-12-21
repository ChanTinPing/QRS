module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostFirstProfile
public import BookPrivateCavitySameMStaticTrueDegreeGateHostSecondNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1100000 in
theorem degree_gate_physical_second_profiles (g : Graph) (T : Finset Offer)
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
    (∀ s∈Set.Icc 0 S,‖exp ℝ ((-s) • A)‖≤X)→
    (∀ e,((C.offers e).card:ℝ)/h≤2)→
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→(Y τ s e q).v a≤1/2)→
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v a)|≤2)→
    (∀ s∈Set.Icc 0 S,∀ τ e,|(Z τ s e).d a|≤P/h ∧ |(Z τ s e).dd a|≤B/h^2) ∧
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→|(Y τ s e q).d a|≤P/h ∧ |(Y τ s e q).dd a|≤B/h^2) ∧
    (∀ s∈Set.Icc 0 S,∀ e,(∑ τ,|(Z τ s e).d a|)≤P*h ∧ (∑ τ,|(Z τ s e).dd a|)≤K) ∧
    (∀ s∈Set.Icc 0 S,∀ e q,q∈C.offers e→(∑ τ,|(Y τ s e q).d a|)≤P ∧ (∑ τ,|(Y τ s e q).dd a|)≤K/h) := by
  intro C H A Z Y B K hOp hCount hHalf hBase
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hxPow (i : ℕ) (hi : i≤4) : X^i≤X^4 := pow_le_pow_right₀ hX hi
  have hx4 : 0≤X^4 := pow_nonneg hX0.le 4
  have hXP : X≤P := by nlinarith only [hxPow 1 (by decide),hP,hx4]
  have hP1 := hX.trans hXP
  have hP0 : 0≤P := zero_le_one.trans hP1
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hF := degree_gate_physical_first_profiles g T hw M hM a h S X D ha hh0 hS hCut hX hSX hD
    hMh hSmall hOp hCount hHalf hBase
  have h1 (s : ℝ) (hs : s∈Set.Icc 0 S) (τ : CutFace T) (e : CutEdge g) : |(Z τ s e).d a|≤P/h :=
    (hF.1 s hs τ e).trans (div_le_div_of_nonneg_right
      (by nlinarith only [hP,hxPow 3 (by decide),hx4]) hh0.le)
  have h2 (s : ℝ) (hs : s∈Set.Icc 0 S) (τ : CutFace T) (e : CutEdge g) (q : CutFace T)
      (hq : q∈C.offers e) : |(Y τ s e q).d a|≤P/h :=
    (hF.2.1 s hs τ e q hq).trans (div_le_div_of_nonneg_right (by linarith only [hXP,hP,hxPow 1 (by decide),hx4]) hh0.le)
  have h3 (s : ℝ) (hs : s∈Set.Icc 0 S) (e : CutEdge g) : (∑ τ,|(Z τ s e).d a|)≤P*h :=
    (hF.2.2.1 s hs e).trans (mul_le_mul_of_nonneg_right (by linarith only [hP,hxPow 3 (by decide),hx4]) hh0.le)
  have h4 (s : ℝ) (hs : s∈Set.Icc 0 S) (e : CutEdge g) (q : CutFace T) (hq : q∈C.offers e) :
      (∑ τ,|(Y τ s e q).d a|)≤P := (hF.2.2.2 s hs e q hq).trans hP
  have hYsm : S*(4*(2:ℝ)/h)≤1/2 := by
    have hX3 : X≤X^3 := pow_le_pow_right₀ hX (show (1:ℕ)≤3 by decide) |>.trans_eq' (pow_one X).symm
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hh0).mpr (by linarith only [hMh,hSX,hX3,hS])
  have hSm1 : X*S*(2*(2*D+3/h)+2*(6*2*2)*S*(2*2/h))≤1/2 := by convert hSmall using 1; ring
  have hSm2 : X*S*(2*2*D+2*(6*2*2)*S*(2*2/h))≤1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hX0.le hS)) hSm1
    linarith only [div_nonneg (by norm_num : (0:ℝ)≤3) hh0.le]
  have hNum := degree_gate_physical_second_numbers ha.1 ha.2 hh hS hX0.le hP1 (hSX.trans hXP) hXP
  have hOrd (τ : CutFace T) := degree_gate_signed_physical_second_ordinary g T hw τ (M τ) (hM τ) a h S X 2 D 2
    ha hh0 hS (P/h) (P/h) (by positivity) (by positivity) hCut hX0.le (by norm_num) hD (by norm_num)
    hOp hCount (fun s hs e q hq=>hHalf s hs τ e q hq)
    (fun s hs e q hq=>hBase s hs τ e q hq) (fun s hs e=>h1 s hs τ e)
    (fun s hs e q hq=>h2 s hs τ e q hq) hYsm hSm1
  have hd1 (s : ℝ) (hs : s∈Set.Icc 0 S) (τ : CutFace T) (e : CutEdge g) : |(Z τ s e).dd a|≤B/h^2 :=
    ((hOrd τ).1 s hs e).trans (by convert hNum.1 using 1; ring)
  have hd2 (s : ℝ) (hs : s∈Set.Icc 0 S) (τ : CutFace T) (e : CutEdge g) (q : CutFace T)
      (hq : q∈C.offers e) : |(Y τ s e q).dd a|≤B/h^2 := ((hOrd τ).2 s hs e q hq).trans (by convert hNum.2.1 using 1; ring)
  have hMix := degree_gate_signed_physical_second_mixed g T hw M hM a h S X 2 D 2 (P/h) (P/h) (B/h^2) (B/h^2)
    (P*h) P ha hh0 hS hCut hX0.le (by norm_num) hD (by norm_num) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hP0 hOp hCount hHalf hBase
    (fun s hs τ e=>⟨h1 s hs τ e,hd1 s hs τ e⟩) (fun s hs τ e q hq=>⟨h2 s hs τ e q hq,hd2 s hs τ e q hq⟩)
    h3 h4 hYsm hSm2
  refine ⟨fun s hs τ e=>⟨h1 s hs τ e,hd1 s hs τ e⟩,
    fun s hs τ e q hq=>⟨h2 s hs τ e q hq,hd2 s hs τ e q hq⟩,?_,?_⟩
  · intro s hs e
    refine ⟨h3 s hs e, (hMix.1 s hs e).trans ?_⟩
    convert hNum.2.2.1 using 1; ring
  · intro s hs e q hq
    refine ⟨h4 s hs e q hq, (hMix.2 s hs e q hq).trans ?_⟩
    convert hNum.2.2.2 using 1; ring

end
end JSP960.BookPrivateCavity

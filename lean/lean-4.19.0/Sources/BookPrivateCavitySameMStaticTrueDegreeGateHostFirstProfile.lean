module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstActual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedFirstActual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOrdinaryRates
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 800000 in
theorem degree_gate_physical_first_profiles (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (a h S X D : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hS : 0≤S)
    (hCut : S<degreeGateNormHorizon h) (hX : 1≤X) (hSX : S≤X) (hD : 0≤D)
    (hMh : 300*X^3≤h) (hSmall : X*S*(4*D+6/h+192*S/h)≤1/2) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h S
    let Y := fun τ=>degreeGateParameterClampedHit (M τ) h S
    (∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤X)→
    (∀ e,((C.offers e).card:ℝ)/h≤2)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→(Y τ s e q).v a≤1/2)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v a)|≤2)→
    (∀ s∈Icc 0 S,∀ τ e,|(Z τ s e).d a|≤300*X^3/h) ∧
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→|(Y τ s e q).d a|≤12*X/h) ∧
    (∀ s∈Icc 0 S,∀ e,(∑ τ,|(Z τ s e).d a|)≤1000*X^3*h) ∧
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→(∑ τ,|(Y τ s e q).d a|)≤10000*X^4) := by
  intro C H A Z Y hOp hCount hHalf hBase
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hX2 : 1≤X^2 := by nlinarith [sq_nonneg (X-1)]
  have hX3 : X≤X^3 := by nlinarith [mul_nonneg hX0.le (sub_nonneg.mpr hX2)]
  have hSh : 16*S≤h := by nlinarith only [hSX,hX3,hMh,hX0.le]
  have hYsm : S*(4*(2:ℝ)/h)≤1/2 := by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hh).mpr (by linarith only [hSh])
  have hSm1 : X*S*(2*(2*D+3/h)+2*(6*2*2)*S*(2*2/h))≤1/2 := by
    convert hSmall using 1; ring
  have hSm2 : X*S*(2*2*D+2*(6*2*2)*S*(2*2/h))≤1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hX0.le hS)) hSm1
    linarith only [div_nonneg (by norm_num : (0:ℝ)≤3) hh.le]
  let U := 2*X*S*(3*(2:ℝ)/h+2*(6*2*2)*S*(2/h))
  have hU : U≤300*X^3/h := by
    have H : U=2*X*S*(6+96*S)/h := by dsimp [U]; ring
    rw [H]
    apply div_le_div_of_nonneg_right _ hh.le
    have h1 := mul_le_mul_of_nonneg_right hSX hX0.le
    have h2 := mul_le_mul hSX hSX hS hX0.le
    have h3 := mul_le_mul_of_nonneg_left h2 hX0.le
    nlinarith only [h1,h3,mul_nonneg hX0.le (sub_nonneg.mpr hX),sq_nonneg X,
      mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hX)]
  have hU1 : U≤1 := hU.trans ((div_le_iff₀ hh).mpr (by simpa using hMh))
  have hV : 2*S*((2*2/h)*U+2/h)≤12*X/h := by
    have h1 : (2*2/h)*U+2/h≤6/h := by
      calc
        _ ≤ (2*2/h)*1+2/h := add_le_add_right (mul_le_mul_of_nonneg_left hU1 (by positivity)) _
        _ = _ := by ring
    exact (mul_le_mul (show 2*S≤2*X by linarith) h1 (by dsimp [U]; positivity)
      (by positivity)).trans_eq (by ring)
  have hOrd (τ : CutFace T) := degree_gate_signed_physical_first_ordinary g T hw τ (M τ) (hM τ) a h S X 2 D 2 ha hh hS hCut
    hX0.le (by norm_num) hD (by norm_num) hOp hCount
    (fun s hs e q hq=>hHalf s hs τ e q hq) (fun s hs e q hq=>hBase s hs τ e q hq) hYsm hSm1
  have hO (s : ℝ) (hs : s∈Icc 0 S) (τ : CutFace T) (e : CutEdge g) : |(Z τ s e).d a|≤300*X^3/h :=
    ((hOrd τ).1 s hs e).trans hU
  have hI (s : ℝ) (hs : s∈Icc 0 S) (τ : CutFace T) (e : CutEdge g) (q : CutFace T)
      (hq : q∈C.offers e) : |(Y τ s e q).d a|≤12*X/h := ((hOrd τ).2 s hs e q hq).trans hV
  have hMOrd : 300*X^3/h≤1 := (div_le_iff₀ hh).mpr (by simpa using hMh)
  let V := 2*X*S*(2*(2*(300*X^3/h)*a*2*(2*2*h)+2*(2*2*h))+2*(6*2*2)*S*(2*(2*2*h)/h))
  have hh1 : 1≤h := by nlinarith only [hMh,hX3,hX]
  have hLV : V≤1000*X^3*h := by
    have hf : 2*(2*(300*X^3/h)*a*2*(2*2*h)+2*(2*2*h))≤48*h := by
      have H : (300*X^3/h)*a≤1 := (mul_le_mul hMOrd ha.2 ha.1 (by norm_num)).trans_eq (by ring)
      calc
        _ = 32*h*((300*X^3/h)*a)+16*h := by ring
        _ ≤ 32*h*1+16*h :=
          add_le_add_right (mul_le_mul_of_nonneg_left H (by positivity)) _
        _ = 2*(2*1*2*(2*2*h)+2*(2*2*h)) := by ring
        _ = _ := by ring
    have hz : 2*(2*2*h)/h=8 := by field_simp ; ring
    dsimp only [V]
    rw [hz]
    have hUpper : 2*X*S*(48*h+384*S)≤1000*X^3*h := by
      have h1 : X*S≤X^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hSX hX0.le
      have h2 : X*S*S≤X^3 := by
        calc
          _≤X^2*X := mul_le_mul h1 hSX hS (sq_nonneg X)
          _=_ := by ring
      nlinarith only [mul_le_mul_of_nonneg_right h1 hh.le,
        mul_nonneg hh.le (sub_nonneg.mpr (show X^2≤X^3 by nlinarith [mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hX)])),
        mul_le_mul_of_nonneg_right hh1 (pow_nonneg hX0.le 3),h2]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hUpper
    have hEq : 2*(6*(2:ℝ)*2)*S*8=384*S := by ring
    rw [hEq]
    exact add_le_add_right hf _
  have hHV : 2*S*((2*2/h)*V+2*(2*2*h)/h)≤10000*X^4 := by
    have hC : (2*2/h)*V≤4000*X^3 := by
      exact (mul_le_mul_of_nonneg_left hLV (by positivity)).trans_eq (by field_simp ; ring)
    have hz : 2*(2*2*h)/h=8 := by field_simp ; ring
    rw [hz]
    have hR : 2*X*(4000*X^3+8)≤10000*X^4 := by
      have H : X≤X^4 := by
        have := mul_nonneg (pow_nonneg hX0.le 3) (sub_nonneg.mpr hX)
        nlinarith only [this,hX3]
      nlinarith only [H,pow_nonneg hX0.le 4]
    exact (mul_le_mul (show 2*S≤2*X by linarith)
      (add_le_add_right hC _) (by dsimp [V]; have := ha.1; positivity) (by positivity)).trans hR
  have hMix := degree_gate_signed_physical_first_mixed g T hw M hM a h S X 2 D 2 (300*X^3/h) (12*X/h)
    ha hh hS hCut hX0.le (by norm_num) hD (by norm_num) (by positivity) (by positivity)
    hOp hCount hHalf hBase hO hI hYsm hSm2
  exact ⟨hO,hI,fun s hs e=>(hMix.1 s hs e).trans hLV,
    fun s hs e q hq=>(hMix.2 s hs e q hq).trans hHV⟩

end
end JSP960.BookPrivateCavity

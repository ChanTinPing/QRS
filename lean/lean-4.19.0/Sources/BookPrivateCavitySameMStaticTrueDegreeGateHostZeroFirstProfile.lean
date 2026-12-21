module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostZeroFirstNumbers
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalMatrix
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 800000 in
theorem degree_gate_physical_zero_first_profile (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (h S X P ζ : ℝ) (hh : 1≤h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hX : 1≤X) (hSX : S≤X) (hXP : X≤P) (hζ : 1/h≤ζ) :
    let C := physicalCatalog g T hw
    let A := degreeGatePhysicalC g T hw h
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h S
    let Y := fun τ=>degreeGateParameterClampedHit (M τ) h S
    let k : CutEdge g→CutFace T→CutFace T→ℝ := fun e q τ=>if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
    let D := 2200*X^3*ζ
    (∀ s∈Set.Icc 0 S,‖exp ℝ ((-s) • A)‖≤X) →
    (∀ e,((C.offers e).card:ℝ)/h≤2 ∧ |((C.offers e).card:ℝ)/h-1|≤ζ) →
    (∀ s∈Set.Icc 0 S,∀ τ e,|(Z τ s e).d 0|≤P/h) →
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→
      |(Y τ s e q).d 0|≤P/h ∧ |(Y τ s e q).v 0|≤8*X/h ∧ (Y τ s e q).v 0≤1/2) →
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v 0)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v 0)|≤2 ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v 0)-1|≤D) →
    (∀ τ e,|(Z τ S e).d 0-degreeGateSignedFirstKernel A h S (fun j=>degreeGateIncWeight τ.1 j.1) e|
      ≤60000*P^6*ζ/h) ∧
    (∀ s∈Set.Icc 0 S,∀ τ e q,q∈C.offers e→
      |(Y τ s e q).d 0+s*k e q τ/h|≤2212*P^4*ζ/h) := by
  intro C A Z Y k D hOp hRows hZ hY hExp
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hx0 : 0<X := zero_lt_one.trans_le hX
  have hp0 : 0<P := hx0.trans_le hXP
  have hζ0 : 0≤ζ := (one_div_pos.mpr hh0).le.trans hζ
  have hD0 : 0≤D := by dsimp [D]; positivity
  have H := degree_gate_zero_first_moving_numbers hh hX hS hSX hXP hζ
  refine ⟨?_,?_⟩
  · intro τ e
    exact (degree_gate_signed_zero_physical_first_kernel g T hw τ (M τ) (hM τ)
      h S X 2 D D (8*X/h) 2 ζ (P/h) (P/h) hh0 hS hCut hx0.le (by norm_num)
      hD0 hD0 (by positivity) hζ0 (by positivity) (by positivity) hOp hRows
      (fun s hs i=>hZ s hs τ i) (fun s hs i q hq=>hY s hs τ i q hq)
      (fun s hs i q hq=>hExp s hs τ i q hq) e).trans H.1
  · intro s hs τ e q hq
    have hk0 : 0≤k e q τ := by dsimp [k]; split_ifs <;> norm_num
    have hk1 : k e q τ≤1 := by dsimp [k]; split_ifs <;> norm_num
    have H' := degree_gate_zero_hit_linear_error g T hw τ (M τ) (hM τ) h S 2 D (P/h) (P/h)
      hh0 hS hCut (by norm_num) hD0 (by positivity) (fun u hu i=>hZ u hu τ i)
      (fun u hu i j hj=>⟨(hY u hu τ i j hj).1,(hY u hu τ i j hj).2.2⟩)
      (fun u hu i j hj=>(hExp u hu τ i j hj).2) s hs e q hq
    refine H'.trans ?_
    refine le_trans ?_ H.2
    have hz : D*k e q τ≤D := (mul_le_mul_of_nonneg_left hk1 hD0).trans_eq (mul_one _)
    exact mul_le_mul hs.2 (div_le_div_of_nonneg_right (add_le_add_left hz _) hh0.le)
      (by positivity) hS

end
end JSP960.BookPrivateCavity

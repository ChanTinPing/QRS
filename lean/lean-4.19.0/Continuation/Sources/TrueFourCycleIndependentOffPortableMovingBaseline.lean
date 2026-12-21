module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineNumbers
public import BookPrivateCavitySameMStaticTrueDegreeGateMovingBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualCal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 800000 in
/-- Moving calibration with the physical row input and semigroup separated.
The rate of the row bound is no longer tied to canonicalBFLM. -/
theorem off_degree_gate_portable_moving_baseline
    (G : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible G q)
    (h δ P : ℝ) (hh : 0<h) (hδ : 0≤δ) (hP : 0≤P)
    (hRows : ∀ e : CutEdge G,
      |1-(((physicalCatalog G T hw).offers e).card:ℝ)/h|≤δ)
    (hSem : ∀ t∈Icc 0 (degreeGateNormHorizon h),
      ‖exp ℝ ((-t) • physicalTransition G T hw h)‖≤P) :
    let R := degreeGateNormHorizon h
    ∀ (X ζ : ℝ),1≤X→R≤X→P≤X→δ≤1→δ≤ζ→1/h≤ζ→3200*X^2*(1000*X^3*ζ)≤1→
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge G) (CutFace T))),
    Tendsto ((physicalCatalog G T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
    ∀ s₀ : ℝ,0≤s₀→s₀<R→∀ b ∈ Icc (0:ℝ) 1,
    let C := physicalCatalog G T hw
    let Z := C.degreeGateParameterClampedLog M h s₀
    let Y := degreeGateParameterClampedHit M h s₀
    (∀ s∈Icc 0 s₀,∀ e,|(Z s e).v b|≤500*X^3*ζ) ∧
    (∀ s∈Icc 0 s₀,∀ e q,q∈C.offers e→
      (0≤(Y s e q).v b ∧ |(Y s e q).v b|≤8*R/h ∧ (Y s e q).v b≤1/2) ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v b)|≤2 ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v b)-1|≤2200*X^3*ζ ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v b)|≤2 ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v b)-1|≤2200*X^3*ζ) := by
  intro R X ζ hX hRX hPX hδ1 hδζ hinv hsml τ M hM s₀ hs₀ hs₀R b hb C Z Y
  let R₀ := 1000*X^3*ζ
  obtain ⟨hlow,hhigh,hη,hηcap,hηr,hmarg⟩ := degree_gate_moving_baseline_numbers hh (hs₀.trans hs₀R.le)
    hP (show (0:ℝ)≤2 by norm_num) hδ hX hRX hPX le_rfl hδζ hinv hsml
  have hCard (e : CutEdge G) : (((physicalCatalog G T hw).offers e).card:ℝ)/h≤2 := by
    linarith only [(abs_le.mp (hRows e)).1,hδ1]
  have hBase := degree_gate_signed_physical_baseline G T hw τ M hM b h s₀ R₀ δ 2 P hb hh hs₀ hs₀R
    hlow hhigh hδ (by norm_num) hP (by simpa only [degree_gate_physical_gate_transition] using hSem)
    hCard hRows hηr hη hmarg
  have hEta : degreeGateCavityError h R R₀ δ 2 P≤500*X^3*ζ :=
    hηcap.trans_eq (by ring)
  have hRho : 8*R/h≤8*X*ζ := by
    rw [div_eq_mul_inv,←one_div]
    gcongr
  have hz : 0<ζ := (one_div_pos.mpr hh).trans_le hinv
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hX3 : X≤X^3 := by nlinarith [mul_nonneg hX0.le (sq_nonneg (X-1))]
  have hRho' := hRho.trans (show 8*X*ζ≤8*X^3*ζ by gcongr)
  refine ⟨fun s hs e'=>(hBase.1 s hs e').trans hEta,?_⟩
  intro s hs e' q hq
  obtain ⟨hY,hF,hFd,hB,hBd⟩ := hBase.2 s hs e' q hq
  have hS : 0≤X^3*ζ := by positivity
  refine ⟨hY,hF,hFd.trans ?_,hB,hBd.trans ?_⟩ <;> linarith only [hEta,hRho',hS]

#print axioms off_degree_gate_portable_moving_baseline
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

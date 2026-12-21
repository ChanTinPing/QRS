module

public import TrueFourCycleIndependentOffSameCutStoppedGate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set NormedSpace JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

theorem off_deep_good_fixed_dial_factors {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ G : Graph, offDeepWheelGood N i G →
    let h := sharedBFLD N i
    let R := degreeGateNormHorizon h
    let δ := bflSignedWeight offDeepM 1 0 * sharedBFLζ N offDeepM offDeepGamma i
    let P := (N:ℝ)^v
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ q∈T,Eligible G q := fun _ hq=>(mem_filter.mp hq).2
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


  filter_upwards [
    off_portable_same_cut_gate_factors (η:=offDeepEta) (γ:=offDeepGamma) (a:=offDeepA)
      offDeepM offDeepJ (by norm_num [offDeepM]) (by norm_num [offDeepEta])
      (by norm_num [offDeepEta]) (by norm_num [offDeepM,offDeepEta])
      (by norm_num [offDeepA]) hv (by norm_num [offDeepA,offDeepEta])
      (by norm_num [offDeepJ]) (by norm_num [offDeepEta,offDeepJ])] with N h
  intro i G hg
  exact h i G hg.1.2 hg.1.1 hg.2

#print axioms off_deep_good_fixed_dial_factors
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

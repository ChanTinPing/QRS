module

public import TrueFourCycleLongInjectiveActualWideTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

/-- Production ordinary positively shared injective long sector.
The actual accepted original prefix law is used at nominal center.
B=0 includes one common birth with no earlier trunk,
and does not include any zero-common-history root fork. -/
theorem native_ordinary_positive_trunk_long_nominal_lower_tail (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i) →
      ∀ ε : ℝ,0<ε →
      Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
        (longInjectiveNativeWideAcceptedDebt N 0 L base (depth N)
          (fun _=>offShortReleaseActualGradient N base) w < -(ε*(N:ℝ)^(3/2:ℝ)))))
        atTop (𝓝 0) := by
  obtain ⟨C,hC,hG⟩ := longInjective_native_nominal_trace_guard base
  let a := nativeGradientA
  let v := longInjectiveGradGain/512
  have hg := longInjective_exponents.1.trans longInjective_exponents.2.1
  have ha : 0<a := by norm_num [a,nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have haε : a/4≤2*sharedCutEta := by
    norm_num [a,nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hv : 0<v := by unfold v; positivity
  have hV : 5*v<longInjectiveGamma := by
    norm_num [v,longInjectiveGradGain,longInjectiveGamma,longInjectiveEta,longInjectiveSlack,
      terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hVG : longInjectiveSlack+4*v<3*longInjectiveGradGain/8 := by
    unfold v longInjectiveSlack
    linarith only [hg]
  have hVS : v≤longInjectiveGradGain/32 := by unfold v; linarith only [hg]
  exact longInjective_actual_wide_accepted_lower_tail ha haε hv hV hVG hVS hC.le
    0 base (fun N _=>offShortReleaseActualGradient N base) hG
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

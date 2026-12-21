module

public import TrueFourCycleLongInjectiveActualWideTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

private theorem off_native_retained_score_neg (N d : ℕ) (G : Graph)
    (A : Finset DegreeGateHostMarkedObject) (grad : Edge→ℝ) (b : ℝ) :
    offNativeRetainedDialScore N d G A (fun e=>-grad e) b=
      -offNativeRetainedDialScore N d G A grad b := by
  simp only [offNativeRetainedDialScore,neg_mul,sum_neg_distrib,mul_neg,neg_div]

theorem longInjective_wide_accepted_debt_neg (N B L : ℕ) (base : Offer)
    (depth : ℕ→ℕ) (grad : ℕ→Graph→Edge→ℝ) (w : PrefixTrace (lowerCommonSteps N)) :
    longInjectiveNativeWideAcceptedDebt N B L base depth (fun i G e=>-grad i G e) w=
      -longInjectiveNativeWideAcceptedDebt N B L base depth grad w := by
  unfold longInjectiveNativeWideAcceptedDebt
  simp_rw [off_native_retained_score_neg,mul_neg,intervalIntegral.integral_neg,Finset.sum_neg_distrib]

/-- The same native accepted positive-history wide roster in both signs.
The minimum depth is chosen before the rank and works in either sign. -/
theorem longInjective_actual_wide_accepted_abs_tail
    {a v C : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hV : 5*v<longInjectiveGamma)
    (hVG : longInjectiveSlack+4*v<3*longInjectiveGradGain/8)
    (hVS : v≤longInjectiveGradGain/32) (hC : 0≤C)
    (B : ℕ) (base : Offer) (grad : ℕ→ℕ→Graph→Edge→ℝ)
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (longInjectiveRetainedGradientGuard a C grad N) 0
        (physicalCompleteGraph N) w))) atTop (𝓝 0)) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i) →
      ∀ ε : ℝ,0<ε →
      Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
        (ε*(N:ℝ)^(3/2:ℝ)≤
          |longInjectiveNativeWideAcceptedDebt N B L base (depth N) (grad N) w|))) atTop (𝓝 0) := by
  let ng := fun N i G e=>-grad N i G e
  have hEq (N : ℕ) :
    longInjectiveRetainedGradientGuard a C ng N=longInjectiveRetainedGradientGuard a C grad N := by
    funext i G
    apply propext
    simp only [longInjectiveRetainedGradientGuard,ng,abs_neg]
  have hGuard' : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (longInjectiveRetainedGradientGuard a C ng N) 0
        (physicalCompleteGraph N) w))) atTop (𝓝 0) := by simpa only [hEq] using hGuard
  obtain ⟨P,hP⟩ := longInjective_actual_wide_accepted_lower_tail ha haε hv hV hVG hVS hC B base grad hGuard
  obtain ⟨Q,hQ⟩ := longInjective_actual_wide_accepted_lower_tail ha haε hv hV hVG hVS hC B base ng hGuard'
  refine ⟨max P Q,?_⟩
  intro L hL
  obtain ⟨A,hA⟩ := hP L ((le_max_left _ _).trans hL)
  obtain ⟨B₁,hB₁⟩ := hQ L ((le_max_right _ _).trans hL)
  refine ⟨fun N i=>max (A N i) (B₁ N i),?_⟩
  intro depth hDepth ε hε
  have hPlus := hA depth (fun N i=>(le_max_left _ _).trans (hDepth N i))
    (ε/2) (by positivity)
  have hMinus := hB₁ depth (fun N i=>(le_max_right _ _).trans (hDepth N i))
    (ε/2) (by positivity)
  have hLim := hPlus.add hMinus
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun N=>?_)) ?_ hLim
  · unfold prob
    exact sum_nonneg (fun w hw=>mul_nonneg ((independentOffPrefixLaw N).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    let P := independentOffPrefixLaw N
    let F := longInjectiveNativeWideAcceptedDebt N B L base (depth N) (grad N)
    let M := longInjectiveNativeWideAcceptedDebt N B L base (depth N) (ng N)
    let t := (ε/2)*(N:ℝ)^(3/2:ℝ)
    refine (prob_mono_on P _ (fun w=>decide (F w < -t) || decide (M w < -t)) ?_).trans
      (finite_prob_or_bound _ _ _)
    intro w _ hw
    have H : ε*(N:ℝ)^(3/2:ℝ)≤|F w| := of_decide_eq_true hw
    have hLt : t<ε*(N:ℝ)^(3/2:ℝ) :=
      mul_lt_mul_of_pos_right (by linarith only [hε])
        (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _)
    have hTail := hLt.trans_le H
    apply Bool.or_eq_true_iff.mpr
    by_cases hF : 0≤F w
    · rw [abs_of_nonneg hF] at hTail
      have hOdd : M w = -F w := longInjective_wide_accepted_debt_neg N B L base _ _ w
      exact Or.inr (decide_eq_true (by linarith only [hOdd,hTail]))
    · rw [abs_of_neg (lt_of_not_ge hF)] at hTail
      exact Or.inl (decide_eq_true (by linarith only [hTail]))

theorem longInjective_actual_nominal_wide_accepted_abs_tail
    (B : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i) →
      ∀ ε : ℝ,0<ε →
      Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
        (ε*(N:ℝ)^(3/2:ℝ)≤
          |longInjectiveNativeWideAcceptedDebt N B L base (depth N)
            (fun _=>offShortReleaseActualGradient N base) w|))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hG⟩ := longInjective_native_nominal_trace_guard base
  let v := longInjectiveGradGain/128
  have hG0 : 0<longInjectiveGradGain := longInjective_exponents.1.trans longInjective_exponents.2.1
  have hv : 0<v := div_pos hG0 (by norm_num)
  have ha : 0<nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have haε : nativeGradientA/4≤2*sharedCutEta := by
    norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hV : 5*v<longInjectiveGamma := by
    norm_num [v,longInjectiveGamma,longInjectiveGradGain,longInjectiveSlack,longInjectiveEta,
      terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hVG : longInjectiveSlack+4*v<3*longInjectiveGradGain/8 := by
    unfold v longInjectiveSlack
    linarith only [hG0]
  have hVS : v≤longInjectiveGradGain/32 := by unfold v; linarith only [hG0]
  exact longInjective_actual_wide_accepted_abs_tail ha haε hv hV hVG hVS hC.le B base
    (fun N _=>offShortReleaseActualGradient N base) hG

#print axioms longInjective_actual_wide_accepted_abs_tail
#print axioms longInjective_actual_nominal_wide_accepted_abs_tail
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

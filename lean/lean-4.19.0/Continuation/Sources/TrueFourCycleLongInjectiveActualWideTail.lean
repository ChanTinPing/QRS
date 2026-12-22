module

public import TrueFourCycleLongInjectiveActualAcceptedSplit
public import TrueFourCycleLongInjectiveActualNominalGuard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators Interval
noncomputable section

theorem longInjective_actual_wide_accepted_lower_tail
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
        (longInjectiveNativeWideAcceptedDebt N B L base (depth N) (grad N) w <
          -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  classical
  obtain ⟨L₀,hRet⟩ := longInjective_native_retained_accepted_lower_tail
    ha haε hv hV hVG hVS hC B base grad hGuard
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨R,hRet⟩ := hRet L hL
  let Gd := longInjectiveRetainedGradientGuard a C grad
  let H := lowerCommonSteps
  let J (N : ℕ) := longInjectiveMiddleLogCut N 10
  have hg : 0<longInjectiveGradGain := longInjective_exponents.1.trans longInjective_exponents.2.1
  have hGradEventually : ∀ᶠ N : ℕ in atTop,C*(N:ℝ)^(1/2-longInjectiveGradGain)≤(N:ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0<1/2+longInjectiveGradGain by linarith)).eventually_ge_atTop C),
      eventually_ge_atTop (12:ℕ)] with N hC' hn
    have hx : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    refine (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hx.le _)).trans_eq ?_
    rw [←Real.rpow_add hx,show 1/2+longInjectiveGradGain+(1/2-longInjectiveGradGain)=(1:ℝ) by ring,
      Real.rpow_one]
  let DP (N : ℕ) (q : ℕ→ℕ) (D : ℕ→ℕ) : Prop :=
    ∀ (z : PrefixTrace (H N)) (d : ℕ→ℕ),traceGood (Gd N) 0 (physicalCompleteGraph N) z →
      (∀ i,D i≤d i) →
      let Sel (i : ℕ) (G : Graph) := longInjectiveActualComplementSelected N (d i) B L (J N) G base
      |longInjectiveAcceptedMiddleIntegral N z d q 10 Sel (grad N)|≤(972*Real.exp 1)*(N:ℝ)^(-3:ℝ) ∧
      |longInjectiveAcceptedDeepIntegral N z d q Sel (grad N)|≤(N:ℝ)^(-1:ℝ)
  have hD : ∀ᶠ N : ℕ in atTop,∃ q D,DP N q D := by
    filter_upwards [eventually_longInjective_actual_ordinary_middle_tail ha haε hv hV,
      hGradEventually,eventually_ge_atTop (12:ℕ)] with N hMid hGrad hn
    obtain ⟨q,hMid⟩ := hMid (grad N)
    obtain ⟨D,hDeep⟩ := longInjective_actual_accepted_deep_tail N hn base q 1
    refine ⟨q,D,?_⟩
    intro z d hz hd Sel
    have hG (i : ℕ) (G : Graph) (hG : Gd N i G) : ∀ e∈G,|grad N i G e|≤(N:ℝ) :=
      fun e he=>(hG.2 e he).trans hGrad
    have hMidG := traceGood_pointwise_mono (good₁:=Gd N)
      (good₂:=fun i G=>G.Sublist (physicalCompleteGraph N) ∧ t4ActualGood N a i G ∧
        sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G ∧
        ∀ e∈G,|grad N i G e|≤(N:ℝ))
      (fun i G hG'=>⟨hG'.1.1,hG'.1.2.1,hG'.1.2.2.1,hG i G hG'⟩) (H N) 0 _ z hz
    have hDeepG := traceGood_pointwise_mono (good₁:=Gd N)
      (good₂:=fun i G=>G.Sublist (physicalCompleteGraph N) ∧
        (liveProposals (physicalCompleteOffers N) G).Nonempty ∧
        ∀ e∈G,|grad N i G e|≤(N:ℝ))
      (fun i G hG'=>⟨hG'.1.1,degree_gate_t4_good_nonempty N hn a ha i G hG'.1.2.1,
        hG i G hG'⟩) (H N) 0 _ z hz
    refine ⟨?_,hDeep z (grad N) hDeepG d hd Sel⟩
    simpa only [show (7:ℝ)-10= -3 by norm_num] using hMid z hMidG d Sel 10
  let q (N : ℕ) := if E : ∃ q D,DP N q D then E.choose else fun _=>0
  let D (N : ℕ) := if E : ∃ q D,DP N q D then E.choose_spec.choose else fun _=>0
  let A (N i : ℕ) := max (max (R N i) (D N i)) (J N)
  refine ⟨A,?_⟩
  intro depth hA ε hε
  have hR' (N i : ℕ) : R N i≤depth N i :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (hA N i))
  have hD' (N i : ℕ) : D N i≤depth N i :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (hA N i))
  have hJ' (N i : ℕ) : J N≤2*depth N i := by
    have h := (le_max_right (max (R N i) (D N i)) (J N)).trans (hA N i)
    omega
  have hRet' := hRet depth hR' (ε/2) (by linarith)
  have hLim := hGuard.add hRet'
  simp only [add_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Filter.Eventually.of_forall (fun N=>by
      unfold prob
      apply Finset.sum_nonneg
      intro w hw
      apply mul_nonneg ((independentOffPrefixLaw N).weight_nonneg w hw)
      unfold bit
      split <;> norm_num)
  · have hMargin := tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0<(3/2:ℝ) by norm_num)).eventually_ge_atTop ((972*Real.exp 1+1)/(ε/2)))
    filter_upwards [hD,hMargin,eventually_ge_atTop (12:ℕ)] with N hD hMargin hn
    let P := independentOffPrefixLaw N
    let bad (w : PrefixTrace (H N)) := decide (¬traceGood (Gd N) 0 (physicalCompleteGraph N) w)
    let ret (w : PrefixTrace (H N)) := decide (longInjectiveNativeRetainedAcceptedDebt N B L base
      (depth N) (grad N) w < -((ε/2)*(N:ℝ)^(3/2:ℝ)))
    have hDP : DP N (q N) (D N) := by
      unfold q D
      rw [dite_eq_left hD,dite_eq_left hD]
      exact hD.choose_spec.choose_spec
    have hx : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hN3 : (N:ℝ)^(-3:ℝ)≤1 := by simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hx (show (-3:ℝ)≤0 by norm_num)
    have hN1 : (N:ℝ)^(-1:ℝ)≤1 := by simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hx (show (-1:ℝ)≤0 by norm_num)
    have hErr : (972*Real.exp 1)*(N:ℝ)^(-3:ℝ)+(N:ℝ)^(-1:ℝ)≤(ε/2)*(N:ℝ)^(3/2:ℝ) := by
      have H := (div_le_iff₀ (show 0<ε/2 by linarith)).mp hMargin
      have HM := mul_le_mul_of_nonneg_left hN3 (show 0≤972*Real.exp 1 by positivity)
      nlinarith only [H,HM,hN1]
    refine (prob_mono_on P _ (fun w=>bad w || ret w) ?_).trans
      (finite_prob_or_bound P bad ret)
    intro w _ hw
    by_cases hW : traceGood (Gd N) 0 (physicalCompleteGraph N) w
    · have hHost (i : ℕ) (hi : i<H N) :
          let G := longInjectiveAcceptedHostAt (physicalCompleteGraph N) w i
          G.toFinset⊆(physicalCompleteGraph N).toFinset ∧ ∀ f : CutEdge G,f.val.1≤f.val.2 := by
        intro G
        have H := longInjective_accepted_stage_good _ 0 _ w hW i hi.le
        rw [zero_add] at H
        exact ⟨fun f hf=>List.mem_toFinset.mpr (H.1.1.subset (List.mem_toFinset.mp hf)),
          fun f=>(H.1.2.1.1.1.2.1.2.2 f.val (List.mem_toFinset.mp f.property)).1.le⟩
      have hSplit := longInjective_native_wide_accepted_split N B L base (depth N) (q N)
        (grad N) w (hJ' N) hHost
      obtain ⟨hMid,hDeep⟩ := hDP w (depth N) hW (hD' N)
      have hNeg := of_decide_eq_true hw
      rw [hSplit] at hNeg
      have hBad : longInjectiveNativeRetainedAcceptedDebt N B L base (depth N) (grad N) w <
          -((ε/2)*(N:ℝ)^(3/2:ℝ)) := by
        linarith only [hNeg,(abs_le.mp hMid).1,(abs_le.mp hDeep).1,hErr]
      simp [bad,ret,hW,hBad]
    · simp [bad,hW]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

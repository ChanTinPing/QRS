module

public import TrueFourCycleEffectiveProxyForecastNativeBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRawEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Set Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.CriticalQuery.FixedSample
open scoped Classical BigOperators Topology
noncomputable section

theorem effective_proxy_forecast_strong_rank_good {a : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) :
    ∃ r : ℕ, Tendsto (fun n : ℕ => prob (actualRankLaw (physicalCompleteOffers n))
      (fun ξ=>!actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (degreeGateStrongPrefix n r a) ξ)) atTop (𝓝 0) := by
  classical
  let c := a/12
  have haThin : a≤2*sharedCutEta := haγ.le.trans (by
    norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  have hc : 0<c := by unfold c; positivity
  have hca : 6*c≤a := by unfold c; linarith
  obtain ⟨r,hUp⟩ := degree_gate_strong_prefix_base_loss hc hca (hca.trans haThin)
    ((hca.trans haThin).trans (by norm_num [sharedCutEta])) 1 (by norm_num)
  refine ⟨r,?_⟩
  have hcast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have H := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hcast).const_mul (7:ℝ)
  simp only [mul_zero] at H
  apply squeeze_zero' _ _ H
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · filter_upwards [hUp,t4_eventually_cut_gate ha haγ 1 (by norm_num)] with n hUp hT4
    let P := actualRankLaw (physicalCompleteOffers n)
    let A := actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (t4ActualGood n a)
    let B := actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (degreeGateStrongPrefix n r a)
    have hT4' : prob P (fun ξ=>!A ξ)≤5*(n:ℝ)^(-1:ℝ) := hT4
    have hUp' : prob P (fun ξ=>A ξ && !B ξ)≤2*(n:ℝ)^(-1:ℝ) := hUp
    refine (prob_mono_on P _ (fun ξ=>(!A ξ) || (A ξ && !B ξ)) ?_).trans ?_
    · intro ξ _ h
      change (!B ξ)=true at h
      cases A ξ <;> simp only [h,Bool.not_false,Bool.not_true,Bool.true_or,Bool.true_and,Bool.false_or]
    · exact ((finite_prob_or_bound _ _ _).trans (add_le_add hT4' hUp')).trans_eq (by simp only [Function.comp_apply]; ring)

/-- Same H, exact unbanned private field, and center that is measurable
with respect to the actual accepted history. This statement consumes
the already established native edge precision, native suffix mean
bias, and prefix row energy; no earlier-cut predictor and no r3
true/private edge L1 are imported. -/
theorem effective_proxy_native_forecast_recenter_whp (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ => prob (actualRankLaw (physicalCompleteOffers n)) (fun ξ => decide
      (ε*(n:ℝ)^(3/2:ℝ) <
        |signedC4 (signedCenter (nativePrefixGradientField n (t4ActualPrefixHost n ξ) base)
            (nativeC4PrefixPredictedDensity n ξ)) -
          signedC4 (signedCenter (nativePrefixGradientField n (t4ActualPrefixHost n ξ) base)
            (effectiveProxyNominalCenter n))|))) atTop (𝓝 0) := by
  classical
  let a := canonicalBFLGamma/2
  let v := canonicalBFLGamma/10000000
  let κ := min 1 (ε/336)
  have ha : 0<a := by norm_num [a,canonicalBFLGamma,canonicalBFLM]
  have haγ : a<canonicalBFLGamma := by norm_num [a,canonicalBFLGamma,canonicalBFLM]
  have haε : a/4≤2*sharedCutEta := by norm_num [a,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hv : 0<v := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hv₁ : v≤canonicalBFLGamma/1000000 := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hv₂ : v≤canonicalBFLGamma/10000 := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hκ : 0<κ := lt_min (by norm_num) (by positivity)
  have hκε : 336*κ≤ε := by
    have H := min_le_right (1:ℝ) (ε/336)
    unfold κ
    linarith only [H]
  obtain ⟨r,hGate⟩ := effective_proxy_forecast_strong_rank_good ha haγ
  have hE := degree_gate_finish_prefix_from_pointwise_raw ha haγ hv hv₁
    (degree_gate_proved_actual_pointwise_raw_rate ha haε hv hv₂) base
  have hBias := native_actual_suffix_mean_bias_small ha haγ base 1 (by norm_num)
  have hScale := effective_proxy_forecast_normalized_center_tail κ hκ
  have hLim := hGate.add (hE.add (hBias.add hScale))
  simp only [add_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · filter_upwards [effective_proxy_forecast_actual_private_rows ha haε hv hv₂,
      eventually_ge_atTop (12:ℕ)] with n hRows hn
    let N := (n:ℝ)
    let T := physicalCompleteOffers n
    let H := lowerCommonSteps n
    let G := physicalCompleteGraph n
    let P := actualRankLaw T
    let hostAt (ξ : ActualRank T) := t4ActualPrefixHost n ξ
    let F₁ (ξ : ActualRank T) := !actualRankGate T H G (degreeGateStrongPrefix n r a) ξ
    let F₂ (ξ : ActualRank T) := decide (
      traceGood (t4ActualGood n a) 0 G (t4ActualPrefixTrace n ξ) ∧
      N^((3:ℝ)/2+1/40960)/4 < terminalVectorEnergy
        (lateDegreePredictor n (hostAt ξ) (lateDegreeRootPay n base (hostAt ξ))))
    let F₃ (ξ : ActualRank T) := decide
      (1*N^(9/8:ℝ)<degreeGateNativeSuffixMeanBias n base (hostAt ξ))
    let F₄ (ξ : ActualRank T) := decide
      (κ<N^(2/3:ℝ)*|nativeC4PrefixPredictedDensity n ξ-effectiveProxyNominalCenter n|)
    change prob P _ ≤ prob P F₁+(prob P F₂+(prob P F₃+prob P F₄))
    refine (prob_mono_on P _ (fun ξ=>F₁ ξ || (F₂ ξ || (F₃ ξ || F₄ ξ))) ?_).trans ?_
    · intro ξ _ hBad
      apply Bool.eq_true_of_not_eq_false
      intro hFalse
      simp only [Bool.or_eq_false_iff] at hFalse
      let x := t4ActualPrefixTrace n ξ
      let g := hostAt ξ
      let q := nativeC4PrefixPredictedDensity n ξ
      let R := lateDegreePredictor n g (lateDegreeRootPay n base g)
      have hGood : traceGood (degreeGateStrongPrefix n r a) 0 G x := by
        have H : actualRankGate T H G (degreeGateStrongPrefix n r a) ξ=true :=
          by simpa [F₁] using hFalse.1
        exact of_decide_eq_true H
      have hBasic : traceGood (t4ActualGood n a) 0 G x :=
        traceGood_pointwise_mono (fun _ _ h=>h.1) H 0 G x hGood
      have hg : degreeGateStrongPrefix n r a H g := by
        change degreeGateStrongPrefix n r a (lowerCommonSteps n) (host G x)
        simpa only [zero_add] using native_c4_trace_endpoint _ x hGood
      have hU : terminalVectorEnergy R≤N^((3:ℝ)/2+1/40960)/4 := by
        apply le_of_not_gt
        intro H
        exact (of_decide_eq_false hFalse.2.1) ⟨hBasic,H⟩
      have hB : degreeGateNativeSuffixMeanBias n base g≤N^(9/8:ℝ) := by
        apply le_of_not_gt
        intro H
        apply of_decide_eq_false hFalse.2.2.1
        simpa only [one_mul] using H
      have hC : N^(2/3:ℝ)*|q-effectiveProxyNominalCenter n|≤κ :=
        le_of_not_gt (of_decide_eq_false hFalse.2.2.2)
      obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
      have hLive := degree_gate_t4_good_nonempty n hn a ha H g hg.1
      have hEq := effective_proxy_native_forecast_row_energy_exact (show 2≤n by omega) g base hGeo hLive
      dsimp only at hEq
      rw [show effectiveProxyForecastAtHost n g=q from effective_proxy_forecast_rank_center n ξ] at hEq
      have hN : 1≤N := by unfold N; exact_mod_cast (show 1≤n by omega)
      have hN₀ : 0<N := zero_lt_one.trans_le hN
      have hU' : terminalVectorEnergy R≤N^(8/5:ℝ) := by
        refine hU.trans ?_
        have H := Real.rpow_le_rpow_of_exponent_le hN
          (show ((3:ℝ)/2+1/40960)≤8/5 by norm_num)
        linarith only [H,Real.rpow_nonneg hN₀.le (3/2+1/40960)]
      have hBiasPow :
          4/N*(degreeGateNativeSuffixMeanBias n base g)^2≤4*N^(8/5:ℝ) := by
        have hB₀ : 0≤degreeGateNativeSuffixMeanBias n base g := abs_nonneg _
        have H := pow_le_pow_left₀ hB₀ hB 2
        refine (mul_le_mul_of_nonneg_left H (by positivity)).trans ?_
        have HP : (N^(9/8:ℝ))^2=N^(9/4:ℝ) := by
          rw [pow_two,←Real.rpow_add hN₀];norm_num
        rw [HP]
        calc
          _ = 4*(N^(-1:ℝ)*N^(9/4:ℝ)) := by rw [Real.rpow_neg_one,div_eq_mul_inv];ring
          _ ≤ _ := by
            rw [←Real.rpow_add hN₀]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by norm_num)
      have hE :
          (∑ u,(∑ v,signedCenter (nativePrefixGradientField n g base) q u v)^2)≤5*N^(8/5:ℝ) := by
        rw [hEq]
        linarith only [hU',hBiasPow]
      obtain ⟨hA,hR⟩ := hRows r g hg base
      have hFinal := effective_proxy_forecast_native_budget (show 2≤n by omega) g base q κ
        hκ.le (min_le_left _ _) hC hA hR hE
      exact (not_lt_of_ge (hFinal.trans (mul_le_mul_of_nonneg_right hκε (by positivity))))
        (of_decide_eq_true hBad)
    · exact (finite_prob_or_bound _ _ _).trans (add_le_add_right
        ((finite_prob_or_bound _ _ _).trans (add_le_add_right (finite_prob_or_bound _ _ _) _)) _)

end
end JSP960.TrueFourCycle

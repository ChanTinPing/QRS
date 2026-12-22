module

public import TrueFourCycleSameMOrdinaryThinAnnealedAbsolute
public import TrueFourCycleEffectiveProxyForecastNativeFinish
public import TrueFourCycleRawProxyNativeReferenceRows
public import BookPrivateCavitySameMStaticPositiveT4EdgeScale
@[expose] public section

/-! Source only. Carry the guarded nominal private score to the same
actual rank and the actual forecast center. -/
namespace JSP960.TrueFourCycle
open Real Set Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

theorem actual_private_forecast_signedC4_abs_tail {a : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) (base : Offer)
    (hNominal : ∀ (r : ℕ) (δ : ℝ),0<δ→
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (ordinaryNativePrefixPrivateAbsoluteBad n r (lowerCommonSteps n) a base
          (ordinaryNominalCenter n) (δ*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0))
    (η : ℝ) (hη : 0<η) :
    Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      (η*(n:ℝ)^(3/2:ℝ)≤|signedC4 (signedCenter
        (nativePrefixGradientField n (rawProxyHost n (t4ActualPrefixTrace n ξ)) base)
        (nativeC4PrefixPredictedDensity n ξ))|))) atTop (𝓝 0) := by
  classical
  obtain ⟨r,hGate⟩ := effective_proxy_forecast_strong_rank_good ha haγ
  let δ := η/3
  have hδ : 0<δ := by unfold δ; positivity
  let P (n : ℕ) := actualRankLaw (physicalCompleteOffers n)
  let X (n : ℕ) := (n:ℝ)^(3/2:ℝ)
  let g (n : ℕ) (ξ : ActualRank (physicalCompleteOffers n)) := t4ActualPrefixHost n ξ
  let F (n : ℕ) (ξ : ActualRank (physicalCompleteOffers n)) :=
    signedC4 (signedCenter (nativePrefixGradientField n (g n ξ) base)
      (nativeC4PrefixPredictedDensity n ξ))
  let M (n : ℕ) (ξ : ActualRank (physicalCompleteOffers n)) :=
    signedC4 (signedCenter (nativePrefixGradientField n (g n ξ) base) (effectiveProxyNominalCenter n))
  let B (n : ℕ) (ξ : ActualRank (physicalCompleteOffers n)) :=
    !actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n)
      (physicalCompleteGraph n) (degreeGateStrongPrefix n r a) ξ
  let N (n : ℕ) := ordinaryNativePrefixPrivateAbsoluteBad n r (lowerCommonSteps n) a base
    (ordinaryNominalCenter n) (δ*X n)
  let R (n : ℕ) (ξ : ActualRank (physicalCompleteOffers n)) :=
    decide (δ*X n< |F n ξ-M n ξ|)
  have hRecenter : Tendsto (fun n=>prob (P n) (R n)) atTop (𝓝 0) :=
    effective_proxy_native_forecast_recenter_whp base δ hδ
  have hLimit := hGate.add ((hNominal r δ hδ).add hRecenter)
  simp only [add_zero] at hLimit
  change Tendsto (fun n=>prob (P n) (fun ξ=>decide (η*X n≤|F n ξ|))) atTop (𝓝 0)
  apply squeeze_zero' _ _ hLimit
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun ξ hξ=>mul_nonneg ((P n).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    change prob (P n) _≤prob (P n) (B n)+(prob (P n) (N n)+prob (P n) (R n))
    refine (prob_mono_on (P n) _ (fun ξ=>B n ξ || (N n ξ || R n ξ)) ?_).trans ?_
    · intro ξ _ hBad
      apply Bool.eq_true_of_not_eq_false
      intro hNone
      simp only [Bool.or_eq_false_iff] at hNone
      have hGood : traceGood (degreeGateStrongPrefix n r a) 0 (physicalCompleteGraph n)
          (t4ActualPrefixTrace n ξ) :=
        by
          have hg := hNone.1
          change (!decide (traceGood (degreeGateStrongPrefix n r a) 0 (physicalCompleteGraph n)
            (t4ActualPrefixTrace n ξ))) = false at hg
          simpa using hg
      have hM : |M n ξ|≤δ*X n := le_of_not_gt (fun hLarge=>by
        apply of_decide_eq_false hNone.2.1
        change traceGood (degreeGateStrongPrefix n r a) 0 (physicalCompleteGraph n)
          (t4ActualPrefixTrace n ξ) ∧ δ*X n< |M n ξ|
        exact ⟨hGood,hLarge⟩)
      have hR : |F n ξ-M n ξ|≤δ*X n :=
        le_of_not_gt (of_decide_eq_false hNone.2.2)
      have hF : η*X n≤|F n ξ| := of_decide_eq_true hBad
      have hTri := abs_add_le (F n ξ-M n ξ) (M n ξ)
      rw [sub_add_cancel] at hTri
      have hScale : 0<η*X n := mul_pos hη
        (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _)
      unfold δ at hM hR
      linarith only [hM,hR,hF,hTri,hScale]
    · exact (finite_prob_or_bound _ _ _).trans
        (add_le_add_right (finite_prob_or_bound _ _ _) _)

theorem actual_private_forecast_signedC4_abs_tail_of_thin_sharp
    {a v : ℝ} (ha : 0<a) (haγ : a<canonicalBFLGamma)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v)
    (hv' : v≤canonicalBFLGamma/10000) (base : Offer)
    (hThin : ∀ r : ℕ,Tendsto (fun n : ℕ=>ordinaryNativeThinSharpAbsolute n r a base/
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) (η : ℝ) (hη : 0<η) :
    Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      (η*(n:ℝ)^(3/2:ℝ)≤|signedC4 (signedCenter
        (nativePrefixGradientField n (rawProxyHost n (t4ActualPrefixTrace n ξ)) base)
        (nativeC4PrefixPredictedDensity n ξ))|))) atTop (𝓝 0) :=
  actual_private_forecast_signedC4_abs_tail ha haγ base
    (fun r=>ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_sharp
      ha ha' hv hv' r base (hThin r)) η hη

#print axioms actual_private_forecast_signedC4_abs_tail
#print axioms actual_private_forecast_signedC4_abs_tail_of_thin_sharp
end
end JSP960.TrueFourCycle

module

-- Source-only: true-to-one-reference L1 on the exact accepted prefix law,
-- reducing the stochastic raw-history dependency to its proven Markov event.
public import TrueFourCycleRawProxyNativeComparison
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.CodegreeMomentAssembly
open Set Filter Finset MeasureTheory
open scoped BigOperators Topology Classical
noncomputable section

/-- The reference ODE window, neutral cap, and ordinary live-row bound
are explicit. The original accepted suffix and its conditional means
are not supplied as an assumption. -/
theorem eventually_native_raw_proxy_rank_reference_endpoint :
    ∀ᶠ n : ℕ in atTop,
      let P := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let D := lowerCommonD n
      prob P (fun h=>decide ((n:ℝ)^(7/8:ℝ) < nativeRawProxyErrorAmount n h)) ≤
        2946*(n:ℝ)^(-(1/8):ℝ) ∧
      ∀ (h : PrefixTrace (lowerCommonSteps n)) (x : ℝ→RawProxyState n h),
        8≤D → (rawProxyHost n h).Nodup →
        traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
        RawProxyNativeWindow n h D x →
        (∀ a,rawProxyWeightedRow (rawProxyRefIncidence n h) (fun _=>1) a≤2*D) →
        (∀ t∈Icc (0:ℝ) 1,∀ a j,|rawProxyRefC n h t a j|≤D⁻¹) →
        nativeRawProxyErrorAmount n h ≤ (n:ℝ)^(7/8:ℝ) →
        (∑ a : RawProxyEdge n h,
          |mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
            (fun w=>pind (a.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) -
            (x 1).1 a|) ≤ (n:ℝ)^(1/1000+7/8:ℝ) := by
  filter_upwards [eventually_native_raw_proxy_comparison_weighted,
    eventually_native_raw_proxy_error_amount_tail,eventually_raw_proxy_actual_growth_factor,
    eventually_ge_atTop (1:ℕ)] with n hCmp hTail hScale hn
  intro P D
  refine ⟨hTail,?_⟩
  intro h x hD hG hGood hWin hRows hCap hSmall
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  simp_rw [←native_raw_proxy_full_at_one_is_conditional n h]
  have H := hCmp h x hD hG hGood hWin hRows hCap
  have hErr : 0≤nativeRawProxyErrorAmount n h := native_raw_proxy_error_amount_nonneg n h
  refine H.trans ((mul_le_mul hScale hSmall hErr (Real.rpow_nonneg hN.le _)).trans_eq ?_)
  rw [←Real.rpow_add hN]

#print axioms eventually_native_raw_proxy_rank_reference_endpoint
end
end JSP960.TrueFourCycle

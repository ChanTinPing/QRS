module

-- Source only. One accepted transcript supplies both actual guards,
-- its own terminal density forecast, and its own raw Markov envelope.
public import TrueFourCycleEffectiveMixedActualSharedGuard
public import TrueFourCycleRawProxyNativeErrorTail
public import TrueFourCyclePrefixCenterPolynomial
public import TrueFourCyclePrefixSourceSectorBridge
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

def nativeAdjacentLocalPrefixKeep (n r : ℕ) (a : ℝ) (h : PrefixTrace (lowerCommonSteps n)) : Bool :=
  let G := physicalCompleteGraph n
  let N := (n:ℝ)
  let c := nativePrefixMeanDensity n (host G h)
  decide (traceGood (effectiveActualMixedSharedGuard n r a) 0 G h) &&
    (decide (|c-nativeDegreeScale n/N|≤4*nativePrefixCenterRadius n*(nativeDegreeScale n/N)) &&
      decide (nativeRawProxyErrorAmount n h≤N^(7/8:ℝ)))

theorem native_adjacent_local_prefix_keep_components (n r : ℕ) (a : ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) (hKeep : nativeAdjacentLocalPrefixKeep n r a h=true) :
    traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
      degreeGateStrongPrefix n r a (lowerCommonSteps n) (host (physicalCompleteGraph n) h) ∧
      |nativePrefixMeanDensity n (host (physicalCompleteGraph n) h)-nativeDegreeScale n/(n:ℝ)|≤
         4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) ∧
      nativeRawProxyErrorAmount n h≤(n:ℝ)^(7/8:ℝ) := by
  unfold nativeAdjacentLocalPrefixKeep at hKeep
  dsimp only at hKeep
  rcases Bool.and_eq_true_iff.mp hKeep with ⟨hB,hTail⟩
  rcases Bool.and_eq_true_iff.mp hTail with ⟨hF,hE⟩
  have hGood := of_decide_eq_true hB
  unfold effectiveActualMixedSharedGuard at hGood
  rw [traceGood_pair_guard] at hGood
  have hAna : degreeGateStrongPrefix n r a (lowerCommonSteps n) (host (physicalCompleteGraph n) h) :=
    by simpa only [zero_add] using native_c4_trace_endpoint (degreeGateStrongPrefix n r a) h hGood.2
  exact ⟨hGood.1,hAna,of_decide_eq_true hF,of_decide_eq_true hE⟩

/-- The gate is evaluated on one true accepted prefix. Neither the
forecast nor the raw error bound is conditioned on success of another
gate. A union bound, not independence, pays their complement. -/
theorem eventually_native_adjacent_local_prefix_keep_loss {a c : ℝ}
    (ha : 0<a) (hΓ : a<canonicalBFLGamma) (hc : 0<c) (hca : 6*c≤a)
    (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (u : ℝ) (hu : 0≤u) :
    ∃ r : ℕ,∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=> !nativeAdjacentLocalPrefixKeep n r a h) ≤
      8*(n:ℝ)^(-u)+(8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ))+
        2946*(n:ℝ)^(-(1/8):ℝ) := by
  obtain ⟨r,hGuard⟩ := effective_mixed_actual_shared_guard_loss ha hΓ hc hca hcw hcm u hu
  refine ⟨r,?_⟩
  filter_upwards [hGuard,native_prefix_center_polynomial_any_cut,
    eventually_native_raw_proxy_error_amount_tail] with n hG hF hR
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let G := physicalCompleteGraph n
  let Q := prefixLaw T H G
  let N := (n:ℝ)
  let f (h : PrefixTrace H) : Prop :=
    |nativePrefixMeanDensity n (host G h)-nativeDegreeScale n/N|≤
      4*nativePrefixCenterRadius n*(nativeDegreeScale n/N)
  let A (h : PrefixTrace H) : Bool :=
    !decide (traceGood (effectiveActualMixedSharedGuard n r a) 0 G h)
  let B (h : PrefixTrace H) : Bool := !decide (f h)
  let C (h : PrefixTrace H) : Bool := decide (N^(7/8:ℝ)<nativeRawProxyErrorAmount n h)
  have hA : prob Q A≤8*N^(-u) := by
    rw [←rank_accepted_prefix_probability T H G (completeInitial_nodup n) A]
    exact hG
  have hB : prob Q B≤8*nativePrefixCenterRadius n+4*N^(-2:ℝ) := by
    rw [←rank_accepted_prefix_probability T H G (completeInitial_nodup n) B]
    refine (prob_mono_on _ _ _ (fun w _ hw=>?_)).trans (hF H)
    have hf : ¬ f (t4ActualPrefixTrace n w) := by
      change (!decide (f (t4ActualPrefixTrace n w)))=true at hw
      simpa using hw
    apply decide_eq_true
    have hf' : ¬(|nativePrefixCenterAt n H w-nativeDegreeScale n/N|≤
        4*nativePrefixCenterRadius n*(nativeDegreeScale n/N)) := hf
    exact le_of_lt (lt_of_not_ge hf')
  have hC : prob Q C≤2946*N^(-(1/8):ℝ) := hR
  have hSum : prob Q (fun h=> !nativeAdjacentLocalPrefixKeep n r a h)≤
      prob Q A+prob Q B+prob Q C := by
    unfold prob
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h hh
    rw [←mul_add,←mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Q.weight_nonneg h hh)
    have hK : nativeAdjacentLocalPrefixKeep n r a h =
        (decide (traceGood (effectiveActualMixedSharedGuard n r a) 0 G h) &&
          (decide (f h) && decide (nativeRawProxyErrorAmount n h≤N^(7/8:ℝ)))) := rfl
    change bit (!nativeAdjacentLocalPrefixKeep n r a h) ≤ _
    have hC' : C h = !decide (nativeRawProxyErrorAmount n h≤N^(7/8:ℝ)) := by
      apply Bool.eq_iff_iff.mpr
      simp [C]
    rw [hK,hC']
    by_cases h1 : traceGood (effectiveActualMixedSharedGuard n r a) 0 G h <;>
      by_cases h2 : f h <;> by_cases h3 : nativeRawProxyErrorAmount n h≤N^(7/8:ℝ) <;>
      norm_num [A,B,h1,h2,h3,bit]
  exact hSum.trans (add_le_add (add_le_add hA hB) hC)

#print axioms eventually_native_adjacent_local_prefix_keep_loss
end
end JSP960.TrueFourCycle

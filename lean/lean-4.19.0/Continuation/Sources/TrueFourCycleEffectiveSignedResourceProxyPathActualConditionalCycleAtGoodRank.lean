module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualConditionalCycleBudget
public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankPrivateTerminalL1L2Whp
public import TrueFourCycleEffectiveSignedResourceProxyPathActualForecastCenterCap
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Matrix
noncomputable section

def effectiveProxyConditionalCycleRankBad (n r W : ℕ) (v C : ℝ)
    (ξ : ActualRank (physicalCompleteOffers n)) : Prop :=
  effectiveProxyActualPrivateRankBad n r W v ξ ∨
  (∃ (base : Offer) (u w : Fin n), C*Real.sqrt (n:ℝ)*nativePrefixCenterRadius n <
    |nativeC4LeftGradient n ξ base u w|) ∨
  (n:ℝ)^(-2:ℝ) < effectiveProxyConditionalDegreeFailure n (t4ActualPrefixTrace n ξ) ∨
  (n:ℝ)^(-99/200:ℝ) < |nativeC4PrefixPredictedDensity n ξ|

/-- The signed C4 of actual terminal conditional marginals dominates
that of the same private limiting field, up to an arbitrarily small
error at n^(3/2), on an explicit original-rank good event. There is no
assertion here about dependent ON/adjacent/high-OFF sectors. -/
theorem effective_proxy_conditional_cycle_at_good_rank
    {v : ℝ} (hv : 0 < v) (hvε : v ≤ canonicalBFLGamma/10000) :
    ∃ W r : ℕ, ∃ C > 0,
      Tendsto (fun n : ℕ => prob (actualRankLaw (physicalCompleteOffers n))
        (fun ξ => decide (effectiveProxyActualPrivateRankBad n r W v ξ))) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop,
        prob (actualRankLaw (physicalCompleteOffers n)) (fun ξ => decide
          (∃ (base : Offer) (u w : Fin n),C*Real.sqrt (n:ℝ)*nativePrefixCenterRadius n <
            |nativeC4LeftGradient n ξ base u w|)) ≤
        7*(n:ℝ)^(-1:ℝ)+8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ)) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ ξ : ActualRank (physicalCompleteOffers n),
        ¬effectiveProxyConditionalCycleRankBad n r W v C ξ →
        ∀ base : Offer,
          let h := t4ActualPrefixTrace n ξ
          let q := nativeC4PrefixPredictedDensity n ξ
          signedC4 (signedCenter (nativePrefixGradientField n (rawProxyHost n h) base) q)
            - ε*(n:ℝ)^(3/2:ℝ) ≤
          signedC4 (signedCenter (effectiveProxyActualConditionalMatrix n h) q) := by
  classical
  obtain ⟨W,r,hRank,hMain⟩ := effective_proxy_actual_rank_private_terminal_l1_l2_whp hv hvε
  obtain ⟨C,hC,hGrad⟩ := native_C4_prefix_gradient_rank_power
  refine ⟨W,r,C,hC,hRank,hGrad,?_⟩
  intro ε hε
  have hvSmall : 4*v < terminalUniformDegreeExponent/2 := by
    have hγ : 0 < canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
    unfold terminalUniformDegreeExponent terminalUniformDegreeA
    linarith only [hvε,hγ]
  filter_upwards [hMain (ε/156) (by positivity),
    effective_proxy_conditional_cycle_budget hv.le hC.le hε hvSmall,
    effective_proxy_actual_conditional_row_cap, eventually_ge_atTop (12:ℕ)]
    with n hMain hBudget hRows hn
  intro ξ hGood base h q
  let D := lowerCommonD n
  let Γ := rawProxyRefCatalog n h
  let G := C * Real.sqrt (n:ℝ) * nativePrefixCenterRadius n
  have hSafe : ¬effectiveProxyActualPrivateRankBad n r W v ξ := fun bad => hGood (Or.inl bad)
  have hStrong : traceGood (degreeGateStrongPrefix n r nativeC4CutA) 0
      (physicalCompleteGraph n) h := not_not.mp fun hB => hSafe (Or.inr (Or.inl hB))
  have hg : degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) (rawProxyHost n h) := by
    change degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) (host (physicalCompleteGraph n) h)
    simpa only [zero_add] using native_c4_trace_endpoint _ h hStrong
  obtain ⟨K,hK,hPr,hL,hS⟩ := hMain ξ hSafe
  have hh := complete_accepted_geometry hg.1.1.1.2.1
  have hSort : Canonical (rawProxyHost n h) := fun e he => (hh.2.2 e he).1
  have hBound : ∀ e∈rawProxyHost n h,e.2<n := fun e he => (hh.2.2 e he).2
  obtain ⟨y,hy⟩ := degree_gate_t4_good_nonempty n hn nativeC4CutA native_c4_cut_a_pos
    (lowerCommonSteps n) (rawProxyHost n h) hg.1
  let τ : RawProxyFace n h := ⟨y,hy⟩
  have hFail : effectiveProxyConditionalDegreeFailure n h ≤ (n:ℝ)^(-2:ℝ) :=
    le_of_not_gt fun hb => hGood (Or.inr (Or.inr (Or.inl hb)))
  have hq : |q| ≤ (n:ℝ)^(-99/200:ℝ) :=
    le_of_not_gt fun hb => hGood (Or.inr (Or.inr (Or.inr hb)))
  have hGrad' (u w : Fin n) : |nativeC4LeftGradient n ξ base u w| ≤ G :=
    le_of_not_gt fun hg => hGood (Or.inr (Or.inl ⟨base,u,w,hg⟩))
  have hDval : D = sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  have hD : 0 < D := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hp := native_degree_grid_p_pos hn (le_rfl : lowerCommonSteps n ≤ lowerCommonSteps n)
    rw [hDval]
    change 0 < (n:ℝ)*(sharedBFLp n (lowerCommonSteps n))^2
    positivity
  let A := nativePrefixGradientField n (rawProxyHost n h) base
  let B := effectiveProxyActualConditionalMatrix n h
  let δ := nativeProxyConditionalDelta n h K
  have hAlias (u w : Fin n) : A u w =
      effectiveProxyLiveScalarMatrix (rawProxyHost n h) (fun e => Γ.survive (extendMap K) e 1) u w :=
    effective_proxy_canonical_private_is_native_gradient_field _ base τ K hK u w
  have ha (u w : Fin n) : A u w ∈ Icc (0:ℝ) 2 := by
    rw [hAlias]
    unfold effectiveProxyLiveScalarMatrix
    split
    · exact ⟨(effective_proxy_private_physical_bounds Γ (extendMap K) hD hPr 1
        (by norm_num) _).1.le,(effective_proxy_private_physical_bounds Γ (extendMap K)
          hD hPr 1 (by norm_num) _).2.1⟩
    · norm_num
  have hb (u w : Fin n) : B u w ∈ Icc (0:ℝ) 2 := by
    unfold B effectiveProxyActualConditionalMatrix mean
    let F := suffixLaw (physicalCompleteOffers n) (rawProxyHost n h)
    constructor
    · exact sum_nonneg fun j hj => mul_nonneg (F.weight_nonneg j hj)
        (by dsimp only [pind]; split <;> norm_num)
    · calc
        _ ≤ ∑ j∈F.outcomes,F.weight j := sum_le_sum fun j hj => by
          have H : pind (u ≠ w ∧ canonicalEdge u.val w.val ∈
              suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) j) ≤ 1 := by
            unfold pind
            split <;> norm_num
          simpa only [mul_one] using mul_le_mul_of_nonneg_left H (F.weight_nonneg j hj)
        _ = 1 := F.total
        _ ≤ 2 := by norm_num
  have har (u : Fin n) : (∑ w,A u w) ≤ 6*Real.sqrt (n:ℝ) := by
    simp only [hAlias]
    exact effective_proxy_actual_private_row_mass hn h hg K hPr u
  have hbr (u : Fin n) : (∑ w,B u w) ≤ 6*Real.sqrt (n:ℝ) :=
    (hRows h hh.1 hSort hBound hFail u).trans (by nlinarith only [Real.sqrt_nonneg (n:ℝ)])
  have hGn : 0 ≤ G := by unfold G nativePrefixCenterRadius; positivity
  have hFin := effective_proxy_actual_conditional_cycle_lower
    (show 1 ≤ n by omega) h base τ K hK
    (fun e he => hSort e (List.mem_toFinset.mp he))
    (fun e he => hBound e (List.mem_toFinset.mp he)) q G hGn hq
    ha hb har hbr hGrad'
  have hB := hBudget (∑ e,|δ e|) (∑ e,(δ e)^2) hL hS
  rw [sub_sub] at hFin
  exact (sub_le_sub_left hB _).trans hFin

end
end JSP960.TrueFourCycle

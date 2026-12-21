module

public import TrueFourCycleActualIndependentTwoLegWhp
public import TrueFourCycleIndependentTwoSidedSectorJoin
public import TrueFourCycleEffectiveSignedResourceProxyPathActualForecastDirectEnvelope
public import TrueFourCycleEffectiveSignedResourceProxyPathActualForecastCapacity
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.CriticalQuery.FixedSample
open scoped Classical BigOperators Topology
noncomputable section

def nativeIndependentOffRankNumerator (n : ℕ) (ξ : OriginalRank n) : ℝ :=
  cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n)
    (rawProxyHost n (t4ActualPrefixTrace n ξ)) (nativeC4PrefixPredictedDensity n ξ))

def nativeIndependentOnRankScore (n : ℕ) (ξ : OriginalRank n) : ℝ :=
  signedC4 (nativeIndependentOnMatrix n (t4ActualPrefixTrace n ξ)
    (nativeC4PrefixPredictedDensity n ξ))

def nativePrivateIndependentRankScore (n : ℕ) (ξ : OriginalRank n) (base : Offer) : ℝ :=
  signedC4 (signedCenter (nativePrefixGradientField n (rawProxyHost n (t4ActualPrefixTrace n ξ)) base)
    (nativeC4PrefixPredictedDensity n ξ))

theorem native_independent_on_off_abs_debt_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      (ε*(n:ℝ)^(3/2:ℝ) < |8*nativeIndependentOnRankScore n ξ-nativeIndependentOffRankNumerator n ξ|)))
      atTop (𝓝 0) := by
  classical
  let T := physicalCompleteOffers
  let F (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) := decide
    (∃ p∈Set.Icc (0:ℝ) (nativeDirectDensityEnvelope 4 n),
      ε*(n:ℝ)^(3/2:ℝ) < nativeDirectLiteralProductDebt n p h)
  let A (n : ℕ) := prob (prefixLaw (T n) (lowerCommonSteps n) (physicalCompleteGraph n)) (F n)
  let B (n : ℕ) := prob (actualRankLaw (T n)) (fun ξ => decide
    (nativeC4PrefixPredictedDensity n ξ ∉ Set.Icc (0:ℝ) (nativeDirectDensityEnvelope 4 n)))
  have hA : Tendsto A atTop (𝓝 0) := original_jsp960_late_independent_debt_o_n32 4 ε (by norm_num) hε
  have hB : Tendsto B atTop (𝓝 0) := effective_proxy_prefix_forecast_direct_envelope_small
  have hLim := hA.add hB
  simp only [add_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall fun n => by
      unfold prob
      exact sum_nonneg fun ξ hξ => mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · apply Eventually.of_forall
    intro n
    have hRank : prob (actualRankLaw (T n)) (fun ξ => F n (t4ActualPrefixTrace n ξ)) = A n := by
      unfold A
      exact rank_accepted_prefix_probability (T n) (lowerCommonSteps n) (physicalCompleteGraph n)
        (completeInitial_nodup n) (F n)
    rw [←hRank]
    refine (prob_mono_on _ _ _ ?_).trans (finite_prob_or_bound _ _ _)
    intro ξ _ hBad
    let h := t4ActualPrefixTrace n ξ
    let q := nativeC4PrefixPredictedDensity n ξ
    by_cases hq : q∈Set.Icc (0:ℝ) (nativeDirectDensityEnvelope 4 n)
    · apply Bool.or_eq_true_iff.mpr
      left
      exact decide_eq_true ⟨q,hq,(of_decide_eq_true hBad).trans_le
        (native_independent_on_matrix_to_off_debt n h q)⟩
    · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hq))

private theorem independent_rank_bool_union {P Q : ∀ n, OriginalRank n→Bool}
    (hP : Tendsto (fun n=>prob (t4RankN n) (P n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n=>prob (t4RankN n) (Q n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (t4RankN n) (fun r=>P n r || Q n r)) atTop (𝓝 0) := by
  have H := hP.add hQ
  rw [add_zero] at H
  refine squeeze_zero' (Eventually.of_forall fun n=>?_)
    (Eventually.of_forall fun n=>finite_prob_or_bound _ (P n) (Q n)) H
  unfold prob
  exact sum_nonneg (fun r hr=>mul_nonneg ((t4RankN n).weight_nonneg r hr)
    (by unfold bit; split <;> norm_num))

set_option maxHeartbeats 600000 in
/-- On the actual accepted-prefix law, the signed independent OFF
limit follows from the canonical private C4 limit and the literal
same-witness comparisons. -/
theorem native_independent_off_abs_tail_of_private (base : Offer)
    (hPrivate : ∀ η : ℝ,0<η→Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      (η*(n:ℝ)^(3/2:ℝ)≤|nativePrivateIndependentRankScore n ξ base|))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun w=>decide (ε≤|prefixNaturalIndependentOff n (host (physicalCompleteGraph n) w)|)))
      atTop (𝓝 0) := by
  let η := ε/1048576
  have hη : 0<η := by unfold η; positivity
  let E (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    ε≤|prefixNaturalIndependentOff n (host (physicalCompleteGraph n) w)|
  let cap (n : ℕ) (ξ : OriginalRank n) :=
    nativeC4DensityCapacity n (nativeC4PrefixPredictedDensity n ξ)
  let Bad (n : ℕ) (ξ : OriginalRank n) :=
    (cap n ξ<(n:ℝ)^(3/2:ℝ)/65536) ∨
    (η*(n:ℝ)^(3/2:ℝ) < |8*nativeIndependentOnRankScore n ξ-nativeIndependentOffRankNumerator n ξ|) ∨
    (η*(n:ℝ)^(3/2:ℝ)≤|nativeIndependentOnRankScore n ξ-nativePrivateIndependentRankScore n ξ base|) ∨
    (η*(n:ℝ)^(3/2:ℝ)≤|nativePrivateIndependentRankScore n ξ base|)
  have hLast := independent_rank_bool_union (actual_independent_on_minus_private_abs_tail base η hη)
    (hPrivate η hη)
  have hRest := independent_rank_bool_union (native_independent_on_off_abs_debt_tail η hη) hLast
  have hBad := independent_rank_bool_union effective_proxy_actual_forecast_capacity_small hRest
  have hSafe : Tendsto (fun n=>prob (t4RankN n)
    (fun ξ=>decide (E n (t4ActualPrefixTrace n ξ)))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n=>?_) ?_ hBad
    · unfold prob
      exact sum_nonneg fun r hr=>mul_nonneg ((t4RankN n).weight_nonneg r hr)
        (by unfold bit; split <;> norm_num)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    apply prob_mono_on
    intro ξ _ hInd
    have h := of_decide_eq_true hInd
    simp only [Bool.or_eq_true_iff,decide_eq_true_eq]
    by_contra hClean
    change ¬Bad n ξ at hClean
    let X := (n:ℝ)^(3/2:ℝ)
    let N := nativeIndependentOffRankNumerator n ξ
    let R := nativeIndependentOnRankScore n ξ
    let M := nativePrivateIndependentRankScore n ξ base
    let D := cap n ξ
    have hX : 0<X := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
    have hCap : X/65536≤D := le_of_not_gt (fun hB=>hClean (Or.inl hB))
    have hD := (div_pos hX (by norm_num : (0:ℝ)<65536)).trans_le hCap
    have hDebt : |8*R-N|≤η*X := le_of_not_gt (fun hB=>hClean (Or.inr (Or.inl hB)))
    have hCmp : |R-M|<η*X := lt_of_not_ge (fun hB=>hClean (Or.inr (Or.inr (Or.inl hB))))
    have hM : |M|<η*X := lt_of_not_ge (fun hB=>hClean (Or.inr (Or.inr (Or.inr hB))))
    change ε≤|N/(8*D)| at h
    rw [abs_div,abs_of_pos (show 0<8*D by positivity)] at h
    have hLarge := (le_div_iff₀ (show 0<8*D by positivity)).mp h
    have hTriangle := abs_add_le (N-8*R) (8*(R-M)+8*M)
    rw [show (N-8*R)+(8*(R-M)+8*M)=N by ring,abs_sub_comm N (8*R)] at hTriangle
    have hTriangle₂ := abs_add_le (8*(R-M)) (8*M)
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤8)] at hTriangle₂
    have hScale := mul_le_mul_of_nonneg_left hCap (show 0≤8*ε by positivity)
    have hεX := mul_pos hε hX
    unfold η at hDebt hCmp hM
    nlinarith only [hTriangle,hTriangle₂,hScale,hLarge,hDebt,hCmp,hM,hεX]
  refine hSafe.congr fun n=>?_
  exact rank_accepted_prefix_probability (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n) (completeInitial_nodup n) (fun w=>decide (E n w))

#print axioms native_independent_on_off_abs_debt_tail
#print axioms native_independent_off_abs_tail_of_private
end
end JSP960.TrueFourCycle

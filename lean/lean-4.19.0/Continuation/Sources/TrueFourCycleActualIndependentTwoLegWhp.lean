module

public import TrueFourCycleActualIndependentTwoLegAtRank
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalDegreeAdaptive JSP960.CriticalQuery.FixedSample
open scoped Classical BigOperators Topology
noncomputable section

theorem native_C4_original_rank_tail_mono
    {P Q : ∀ n, OriginalRank n→Prop} {E : ℕ→ℝ}
    (hE : Tendsto E atTop (𝓝 0))
    (hQ : ∀ᶠ n : ℕ in atTop,prob (t4RankN n) (fun r=>decide (Q n r))≤E n)
    (hP : ∀ᶠ n : ℕ in atTop,∀ r, P n r→Q n r) :
    Tendsto (fun n=>prob (t4RankN n) (fun r=>decide (P n r))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hE
  · unfold prob
    exact sum_nonneg (fun r hr=>mul_nonneg ((t4RankN n).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [hQ,hP] with n hQ hP
    exact (prob_mono_on (t4RankN n) _ _ (fun r _ hr=>decide_eq_true (hP r (of_decide_eq_true hr)))).trans hQ

theorem native_C4_original_rank_union_small {P Q : ∀ n, OriginalRank n→Prop}
    (hP : Tendsto (fun n=>prob (t4RankN n) (fun r=>decide (P n r))) atTop (𝓝 0))
    (hQ : Tendsto (fun n=>prob (t4RankN n) (fun r=>decide (Q n r))) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (t4RankN n) (fun r=>decide (P n r∨Q n r))) atTop (𝓝 0) := by
  have H := hP.add hQ
  rw [add_zero] at H
  refine squeeze_zero' (Eventually.of_forall fun n=>?_) (Eventually.of_forall fun n=>?_) H
  · unfold prob
    exact sum_nonneg (fun r hr=>mul_nonneg ((t4RankN n).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num))
  simpa only [Bool.decide_or] using (finite_prob_or_bound (t4RankN n)
    (fun r=>decide (P n r)) (fun r=>decide (Q n r)))

private theorem prefix_C4_radius_tendsto :
    Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (div_pos terminalUniformDegreeExponent_pos (by norm_num))).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)

private theorem prefix_C4_forecast_sqrt_tail :
    Tendsto (fun n=>prob (t4RankN n) (fun r=>decide
      (4/Real.sqrt n<nativeC4PrefixPredictedDensity n r))) atTop (𝓝 0) := by
  have hL := (prefix_C4_radius_tendsto.const_mul (8:ℝ)).add
    (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul 4)
  simp only [mul_zero,add_zero] at hL
  let Q (n : ℕ) (r : OriginalRank n) :=
    4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ))≤
      |nativeC4PrefixPredictedDensity n r-nativeDegreeScale n/(n:ℝ)|
  apply native_C4_original_rank_tail_mono (Q:=Q) hL
  · filter_upwards [native_prefix_center_polynomial_any_cut] with n h
    exact h (lowerCommonSteps n)
  · filter_upwards [prefix_C4_radius_tendsto.eventually_le_const (by norm_num : (0:ℝ)<1/4),
      eventually_ge_atTop (1:ℕ)] with n hρ hn
    intro r hr
    apply le_of_not_gt
    intro hc
    let N := (n:ℝ)
    let d := nativeDegreeScale n/N
    have hN : 0<N := by unfold N; exact_mod_cast (show 0<n by omega)
    have hd : 0≤d := by unfold d nativeDegreeScale; positivity
    have hD : d≤1/Real.sqrt N := by
      unfold d nativeDegreeScale
      refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (show N/2≤N by linarith only [hN.le])) hN.le).trans_eq ?_
      apply (div_eq_div_iff hN.ne' (Real.sqrt_pos.mpr hN).ne').mpr
      simpa only [one_mul,pow_two] using (Real.sq_sqrt hN.le)
    have hRel : 4*nativePrefixCenterRadius n*d≤d := by
      have H := mul_le_mul_of_nonneg_right hρ hd
      linarith only [H]
    have hErr := (abs_lt.mp (hc.trans_le hRel)).2
    change nativeC4PrefixPredictedDensity n r-d<d at hErr
    change 4/Real.sqrt N<nativeC4PrefixPredictedDensity n r at hr
    have h4 : 4/Real.sqrt N=4*(1/Real.sqrt N) := by ring
    rw [h4] at hr
    linarith only [hr,hErr,hD,hd]

set_option maxHeartbeats 750000 in
private theorem prefix_C4_conditional_row_tail :
    Tendsto (fun n=>prob (t4RankN n) (fun r=>decide
      (∃ u : Fin n,6*Real.sqrt n<∑ w,nativeIndependentOnMatrix n (t4ActualPrefixTrace n r) 0 u w)))
      atTop (𝓝 0) := by
  have hL := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul (2:ℝ)
  simp only [mul_zero,Function.comp_apply,Real.rpow_neg_one] at hL
  refine squeeze_zero' (Eventually.of_forall fun n=>?_) ?_ hL
  · unfold prob
    exact sum_nonneg (fun r hr=>mul_nonneg ((t4RankN n).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num))
  filter_upwards [eventually_native_independent_on_conditional_rows] with n h
  let P (w : PrefixTrace (lowerCommonSteps n)) := decide (∃ u : Fin n,
    2*Real.sqrt n<∑ v,nativeIndependentOnMatrix n w 0 u v)
  have hRank := rank_accepted_prefix_probability (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n) (completeInitial_nodup n) P
  refine le_trans ?_ (hRank.trans_le h)
  apply prob_mono_on
  intro r _ hr
  obtain ⟨u,hu⟩ := of_decide_eq_true hr
  apply decide_eq_true
  exact ⟨u,(show 2*Real.sqrt n≤6*Real.sqrt n by linarith only [Real.sqrt_nonneg (n:ℝ)]).trans_lt hu⟩

private theorem prefix_C4_gram_failure_tendsto :
    ∃ C>0,Tendsto (fun n=>prob (t4RankN n) (fun r=>decide
      (∃ (base : Offer) (u w : Fin n),u≠w ∧
        C*nativePrefixCenterRadius n < |nativeC4LeftGram n r base u w|))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hRank⟩ := native_C4_prefix_gram_rank_power
  refine ⟨C,hC,?_⟩
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp hCast).const_mul (7:ℝ)
  have h₂ := prefix_C4_radius_tendsto.const_mul (8:ℝ)
  have h₃ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp hCast).const_mul (4:ℝ)
  have hL := (h₁.add h₂).add h₃
  simp only [mul_zero,add_zero] at hL
  exact native_C4_original_rank_tail_mono hL hRank (Eventually.of_forall fun _ _ h=>h)

private theorem original_rank_bool_union {P Q : ∀ n, OriginalRank n→Bool}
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

set_option maxHeartbeats 400000 in
/-- The original rank uses a single terminal marginal field and forecast
for the two-sided signed C4 comparison with its canonical private field. -/
theorem actual_independent_on_minus_private_abs_tail (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (t4RankN n) (fun ξ=>
      let h := t4ActualPrefixTrace n ξ
      let q := nativeC4PrefixPredictedDensity n ξ
      decide (ε*(n:ℝ)^(3/2:ℝ)≤|signedC4 (nativeIndependentOnMatrix n h q)-
        signedC4 (signedCenter (nativePrefixGradientField n (rawProxyHost n h) base) q)|)))
      atTop (𝓝 0) := by
  let v := canonicalBFLGamma/10000
  have hv : 0<v := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  let a := nativeC4CutA/12
  have ha : 0<a := div_pos native_c4_cut_a_pos (by norm_num)
  have h6 : 6*a≤nativeC4CutA := by unfold a; linarith only [native_c4_cut_a_pos]
  have h6e := h6.trans native_c4_cut_a_thin
  have h6m : 6*a≤1/2 := h6e.trans (by norm_num [sharedCutEta])
  obtain ⟨k,hK⟩ := degree_gate_strong_prefix_base_loss ha h6 h6e h6m 1 (by norm_num)
  obtain ⟨W,hRisk,hWitness⟩ := actual_independent_two_leg_at_good_rank hv le_rfl k
  obtain ⟨C,hC,hGram⟩ := prefix_C4_gram_failure_tendsto
  let Bad (n : ℕ) (ξ : OriginalRank n) :=
    effectiveProxyActualPrivateRankBad n k W v ξ ∨
    ((4/Real.sqrt n<nativeC4PrefixPredictedDensity n ξ) ∨
    ((∃ u : Fin n,6*Real.sqrt n<∑ w,nativeIndependentOnMatrix n (t4ActualPrefixTrace n ξ) 0 u w) ∨
    (∃ (base : Offer) (u w : Fin n),u≠w ∧
      C*nativePrefixCenterRadius n < |nativeC4LeftGram n ξ base u w|)))
  have hRows := original_rank_bool_union prefix_C4_conditional_row_tail hGram
  have hParts := original_rank_bool_union prefix_C4_forecast_sqrt_tail hRows
  have hFirst := effective_proxy_actual_private_rank_bad_small hRisk hK
  have hBad := original_rank_bool_union hFirst hParts
  refine squeeze_zero' (Eventually.of_forall fun n=>?_) ?_ hBad
  · unfold prob
    exact sum_nonneg (fun r hr=>mul_nonneg ((t4RankN n).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num))
  filter_upwards [hWitness C hC.le (ε/2) (by positivity),eventually_ge_atTop (1:ℕ)]
    with n hWitness hn
  apply prob_mono_on
  intro ξ _ hInd
  have hTooLarge := of_decide_eq_true hInd
  simp only [Bool.or_eq_true_iff,decide_eq_true_eq]
  by_contra hGood
  let h := t4ActualPrefixTrace n ξ
  let g := physicalCompleteGraph n
  change ¬Bad n ξ at hGood
  have hSafe : ¬effectiveProxyActualPrivateRankBad n k W v ξ := fun B=>hGood (Or.inl B)
  have hT : traceGood (t4ActualGood n nativeC4CutA) 0 g h :=
    not_not.mp (fun B=>hSafe (Or.inl B))
  have hK : traceGood (degreeGateStrongPrefix n k nativeC4CutA) 0 g h :=
    not_not.mp (fun B=>hSafe (Or.inr (Or.inl B)))
  have hS : traceGood (nativeC4Strong n) 0 g h :=
    not_not.mp (fun B=>hSafe (Or.inr (Or.inr (Or.inl B))))
  have hP : ¬effectiveProxySignedRankBad n W nativeC4CutA v ξ :=
    fun B=>hSafe (Or.inr (Or.inr (Or.inr (Or.inl B))))
  have hR : nativeRawProxyErrorAmount n h≤(n:ℝ)^(7/8:ℝ) :=
    le_of_not_gt (fun B=>hSafe (Or.inr (Or.inr (Or.inr (Or.inr B)))))
  have hK' : degreeGateStrongPrefix n k nativeC4CutA (lowerCommonSteps n) (rawProxyHost n h) := by
    have hEndpoint := native_c4_trace_endpoint _ h hK
    simp only [zero_add] at hEndpoint
    exact hEndpoint
  have hDiff := hWitness ξ hT hS hK' hP hR
    (le_of_not_gt (fun B=>hGood (Or.inr (Or.inl B))))
    (fun u=>le_of_not_gt (fun B=>hGood (Or.inr (Or.inr (Or.inl ⟨u,B⟩)))))
    (fun b u w huw=>le_of_not_gt (fun B=>hGood (Or.inr (Or.inr (Or.inr ⟨b,u,w,huw,B⟩))))) base
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hHalf := mul_lt_mul_of_pos_right (show ε/2<ε by linarith only [hε])
    (Real.rpow_pos_of_pos hn' (3/2:ℝ))
  exact (not_lt_of_ge hTooLarge) (hDiff.trans_lt hHalf)

#print axioms actual_independent_on_minus_private_abs_tail
end
end JSP960.TrueFourCycle

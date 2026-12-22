module

-- Unverified source: actual accepted-prefix unweighted error at the stochastic endpoint.
public import TrueFourCycleNativeRawHistorySource
@[expose] public section

/-! The raw L1 comparison may use a typical raw-error threshold
N^(7/8). The true prefix is unchanged; there is no conditioning on
the continuation survival or on the choice of the solver for the
deterministic proxy. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open Set MeasureTheory intervalIntegral Filter
open scoped Topology BigOperators Interval Classical
noncomputable section

def nativeRawProxyErrorAmount (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  ∑ T∈physicalCompleteOffers n,∑ i : Fin 3,
    ((∫ t in (0:ℝ)..1,nativeRawHistoryEqual n T i h t)+
     (∫ t in (0:ℝ)..1,nativeRawHistoryMixed n T i h t))

theorem native_raw_history_mixed_nonnegative (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    0≤nativeRawHistoryMixed n T i h t := by
  unfold nativeRawHistoryMixed
  rw [raw_proxy_moving_integral_eq _ ht]
  exact intervalIntegral.integral_nonneg_of_forall ht.1 (fun _=>abs_nonneg _)

theorem native_raw_proxy_error_amount_nonneg (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :
    0≤nativeRawProxyErrorAmount n h := by
  unfold nativeRawProxyErrorAmount
  refine Finset.sum_nonneg (fun T _=> Finset.sum_nonneg (fun i _=>add_nonneg ?_ ?_))
  · exact intervalIntegral.integral_nonneg_of_forall zero_le_one (fun t=>abs_nonneg _)
  · exact intervalIntegral.integral_nonneg zero_le_one
      (fun t ht=>native_raw_history_mixed_nonnegative n T i h ht)

theorem eventually_native_raw_proxy_error_amount_mean :
    ∀ᶠ n : ℕ in atTop,
      let P := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      JSP960.BookSingleSurvival.PrefixMixture.mean P (nativeRawProxyErrorAmount n)≤2946*(n:ℝ)^(3/4:ℝ) := by
  filter_upwards [eventually_native_raw_histories_annealed] with n hE
  intro P
  rcases hE with ⟨h₀,h₁⟩
  unfold JSP960.BookSingleSurvival.PrefixMixture.mean nativeRawProxyErrorAmount
  simp only [Finset.mul_sum,mul_add]
  rw [Finset.sum_comm (s:=P.outcomes) (t:=physicalCompleteOffers n)]
  have hFold (T : Offer) :
      (∑ h∈P.outcomes,∑ i : Fin 3,
        (P.weight h*(∫ t in (0:ℝ)..1,nativeRawHistoryEqual n T i h t)+
         P.weight h*(∫ t in (0:ℝ)..1,nativeRawHistoryMixed n T i h t))) =
      (∑ i : Fin 3,∑ h∈P.outcomes,
        (P.weight h*(∫ t in (0:ℝ)..1,nativeRawHistoryEqual n T i h t)+
         P.weight h*(∫ t in (0:ℝ)..1,nativeRawHistoryMixed n T i h t))) := Finset.sum_comm
  simp_rw [hFold,Finset.sum_add_distrib]
  linarith only [h₀,h₁]

/-- A finite prefix-law Markov step, independent of the proxy's ODE
and its source or derivative modules. -/
private theorem raw_proxy_prefix_outcome_markov {W : Type*} (P : OutcomeLaw W)
    (f : W→ℝ) (t : ℝ) (ht : 0<t) (hf : ∀ w∈P.outcomes,0≤f w) :
    prob P (fun w=>decide (t<f w))≤JSP960.BookSingleSurvival.PrefixMixture.mean P f/t := by
  apply (le_div_iff₀ ht).mpr
  unfold prob JSP960.BookSingleSurvival.PrefixMixture.mean
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg _ hw)
  unfold bit
  by_cases h : t<f w
  · simpa only [h,decide_true,ite_true,one_mul] using h.le
  · simp only [h,decide_false,Bool.false_eq_true,ite_false,zero_mul]
    exact hf w hw

theorem eventually_native_raw_proxy_error_amount_tail :
    ∀ᶠ n : ℕ in atTop,
      let P := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      prob P (fun h=>decide ((n:ℝ)^(7/8:ℝ)<nativeRawProxyErrorAmount n h))≤
        2946*(n:ℝ)^(-(1/8):ℝ) := by
  filter_upwards [eventually_native_raw_proxy_error_amount_mean,eventually_ge_atTop (1:ℕ)] with n hMean hn
  intro P
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<(n:ℝ)^(7/8:ℝ) := Real.rpow_pos_of_pos hn' _
  refine (raw_proxy_prefix_outcome_markov P _ _ hp (fun h _=>native_raw_proxy_error_amount_nonneg n h)).trans ?_
  refine (div_le_div_of_nonneg_right hMean hp.le).trans_eq ?_
  rw [mul_div_assoc,←Real.rpow_sub hn']
  norm_num

#print axioms eventually_native_raw_proxy_error_amount_tail
end
end JSP960.TrueFourCycle

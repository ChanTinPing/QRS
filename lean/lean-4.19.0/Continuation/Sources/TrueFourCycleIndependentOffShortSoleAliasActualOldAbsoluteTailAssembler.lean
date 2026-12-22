module

public import TrueFourCycleIndependentOffShortIntegratedAcceptedTail
public import TrueFourCycleIndependentOffShortSoleAliasActualOldHarmonic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter Set MeasureTheory
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

theorem off_short_old_original_accepted_absolute
    (good : ∀ n,PrefixTrace (lowerCommonSteps n)→Bool)
    (cost : ∀ n,ℕ→PrefixTrace (lowerCommonSteps n)→ℝ)
    (price : ℕ→ℕ→ℝ)
    (hEach : ∀ᶠ n : ℕ in atTop,∀ i<lowerCommonSteps n,
       mean (independentOffPrefixLaw n) (fun w=>if good n w then |cost n i w| else 0)≤price n i)
    (hSum : Tendsto (fun n => (∑ i∈Finset.range (lowerCommonSteps n),price n i) /
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hGuard : Tendsto (fun n => prob (independentOffPrefixLaw n) (fun z=> !(good n z))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => prob (independentOffPrefixLaw n)
      (fun z=>decide (ε*(n:ℝ)^(3/2:ℝ) <
        |∑ i∈Finset.range (lowerCommonSteps n),cost n i z|))) atTop (𝓝 0) := by
  let B (n : ℕ) (z : PrefixTrace (lowerCommonSteps n)) :=
    ∑ i∈Finset.range (lowerCommonSteps n),if good n z then |cost n i z| else 0
  let b (n : ℕ) := ε*(n:ℝ)^(3/2:ℝ)
  have hNon (n : ℕ) (z : PrefixTrace (lowerCommonSteps n)) : 0≤B n z := by
    unfold B
    apply Finset.sum_nonneg
    intro i hi
    split <;> positivity
  have hPos : ∀ᶠ n : ℕ in atTop,0<b n := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    unfold b
    exact mul_pos hε (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _)
  have hLim := hSum.div_const ε
  rw [zero_div] at hLim
  have hMean : Tendsto (fun n=>mean (independentOffPrefixLaw n) (B n)/b n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hLim
    · filter_upwards [hPos] with n hn
      apply div_nonneg _ hn.le
      unfold mean
      exact Finset.sum_nonneg fun w hw=>mul_nonneg
        ((independentOffPrefixLaw n).weight_nonneg w hw) (hNon n w)
    · filter_upwards [hPos,hEach] with n hn hE
      have hNormalized :
          (∑ i∈Finset.range (lowerCommonSteps n),price n i)/(n:ℝ)^(3/2:ℝ)/ε =
          (∑ i∈Finset.range (lowerCommonSteps n),price n i)/b n := by
        unfold b
        rw [div_div,mul_comm]
      rw [hNormalized]
      apply div_le_div_of_nonneg_right _ hn.le
      unfold mean B
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i hi=>hE i (Finset.mem_range.mp hi)
  have hP := off_signed_stopped_debt_tail (fun n=>independentOffPrefixLaw n) B b hNon hPos hMean
  have hUpper := hGuard.add hP
  simp only [add_zero] at hUpper
  apply squeeze_zero' _ _ hUpper
  · exact Filter.Eventually.of_forall fun n => by
      unfold prob
      apply Finset.sum_nonneg
      intro z hz
      apply mul_nonneg ((independentOffPrefixLaw n).weight_nonneg z hz)
      unfold bit
      split <;> norm_num
  · apply Filter.Eventually.of_forall
    intro n
    refine (JSP960.BookJointSurvival.prob_mono_on (independentOffPrefixLaw n) _
      (fun w => !good n w || decide (b n < B n w)) ?_).trans
        (finite_prob_or_bound (independentOffPrefixLaw n) _ _)
    intro z _ hz
    have hNeg := of_decide_eq_true hz
    by_cases hG : good n z=true
    · have hAbs := Finset.abs_sum_le_sum_abs (fun i=>cost n i z)
        (Finset.range (lowerCommonSteps n))
      have hB : b n<B n z := by
        unfold B
        simp only [ite_eq_left hG]
        exact hNeg.trans_le hAbs
      simp [hG,hB]
    · have h0 : good n z=false := Bool.eq_false_iff.mpr hG
      simp [h0]


theorem off_short_old_accepted_integrated_absolute_tail
    (good : ℕ→ℕ→Graph→Prop) (F : ℕ→ℕ→Graph→ℝ→ℝ)
    (price : ℕ→ℕ→ℝ)
    (hC : ∀ N i G,Continuous (F N i G))
    (hPay : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ b∈Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (good N)
        (fun G=>|F N i G b|) i 0 (physicalCompleteGraph N)≤price N i)
    (hSum : Tendsto (fun n => (∑ i∈Finset.range (lowerCommonSteps n),price n i) /
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hGuard : Tendsto (fun N =>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ i∈Finset.range (lowerCommonSteps N), ∫ b in (0:ℝ)..1,
          (1-b)*F N i (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) b|))) atTop (𝓝 0) := by
  let keep (N : ℕ) (w : PrefixTrace (lowerCommonSteps N)) :=
    decide (traceGood (good N) 0 (physicalCompleteGraph N) w)
  let score (N i : ℕ) (G : Graph) := ∫ b in (0:ℝ)..1,(1-b)*F N i G b
  let cost (N i : ℕ) (w : PrefixTrace (lowerCommonSteps N)) :=
    score N i (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w)
  have hBad : Tendsto (fun n=>prob (independentOffPrefixLaw n) (fun w=> !(keep n w))) atTop (𝓝 0) := by
    simpa only [keep,decide_not] using hGuard
  have hEach : ∀ᶠ n : ℕ in atTop,∀ i<lowerCommonSteps n,
      mean (independentOffPrefixLaw n) (fun w=>if keep n w then |cost n i w| else 0)≤price n i := by
    filter_upwards [hPay] with n hp
    intro i hi
    have hProj := off_native_full_prefix_to_stopped_host (physicalCompleteOffers n) (good n)
      (fun G=>|score n i G|) (fun G=>abs_nonneg _) i
      (lowerCommonSteps n) 0 (physicalCompleteGraph n) hi.le
    have hInt := off_native_guarded_integrated_cost_bound (physicalCompleteOffers n)
      (good n) (F n i) (hC n i) i 0 (physicalCompleteGraph n) (price n i) (hp i hi)
    simpa only [independentOffPrefixLaw,cost,keep,decide_eq_true_eq] using hProj.trans hInt
  exact off_short_old_original_accepted_absolute keep cost price hEach hSum hBad ε hε


end
end JSP960.TrueFourCycle

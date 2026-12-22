module

public import TrueFourCycleIndependentOffShortOriginalWeightedFibre
public import TrueFourCycleIndependentOffPaidMiddleTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- This is the native accepted-prefix lower-tail assembler for the
retained short block. Each cost uses the *same full prefix law* and
trace guard, so no summation union loss over accepted times appears. -/
theorem off_short_original_accepted_one_sided
    (good : ∀ n,PrefixTrace (lowerCommonSteps n)→Bool)
    (cost : ∀ n,ℕ→PrefixTrace (lowerCommonSteps n)→ℝ)
    (price : ℕ→ℕ→ℝ)
    (hEach : ∀ᶠ n : ℕ in atTop,∀ i < lowerCommonSteps n,
       mean (independentOffPrefixLaw n) (fun w=>if good n w then |cost n i w| else 0)≤price n i)
    (hSum : Tendsto (fun n => (∑ i∈Finset.range (lowerCommonSteps n),price n i) /
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (hGuard : Tendsto (fun n => prob (independentOffPrefixLaw n) (fun z=> !(good n z))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => prob (independentOffPrefixLaw n)
      (fun z=>decide ((∑ i∈Finset.range (lowerCommonSteps n),cost n i z) <
        -(ε*(n:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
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
      rw [show (∑ i∈Finset.range (lowerCommonSteps n),price n i)/(n:ℝ)^(3/2:ℝ)/ε =
        (∑ i∈Finset.range (lowerCommonSteps n),price n i)/b n by unfold b; rw [div_div,mul_comm]]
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
    refine le_trans ?_ (finite_prob_or_bound (independentOffPrefixLaw n) _ _)
    apply BookJointSurvival.prob_mono_on
    intro z _ hz
    have hNeg := of_decide_eq_true hz
    by_cases hG : good n z=true
    · have hAbs := Finset.abs_sum_le_sum_abs (fun i=>cost n i z)
        (Finset.range (lowerCommonSteps n))
      have hSumLow := neg_abs_le (∑ i∈Finset.range (lowerCommonSteps n),cost n i z)
      change (∑ i∈Finset.range (lowerCommonSteps n),cost n i z) < -b n at hNeg
      have hAbsLow : b n < |∑ i∈Finset.range (lowerCommonSteps n),cost n i z| := by
        linarith only [hNeg, hSumLow]
      have hB : b n < B n z := by
        unfold B
        simp only [ite_eq_left hG]
        exact hAbsLow.trans_le hAbs
      simp [hG,hB]
    · have h0 : good n z=false := Bool.eq_false_iff.mpr hG
      simp [h0]

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleRestoreRankRemainderEndpoint
public import TrueFourCycleRestoreSupportAggregate
public import TrueFourCycleHigherOffAcceptedRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly JSP960.RemovalProcess
open scoped Topology Classical BigOperators
noncomputable section

/-- Keep genuine ordered units and make the residual event comparison
    explicit. The three files following the literal coefficient need
    only supply two absolute mean budgets and one pointwise signed bill. -/
theorem restore_residual_pointwise_of_three (raw main A B C cap : ℝ)
    (hRaw : main+A+B+C≤raw) (hA : |A|≤cap/360)
    (hB : |B|≤cap/360) (hC : |C|≤cap/360) :
    main-cap/120≤raw := by
  linarith only [hRaw,(abs_le.mp hA).1,(abs_le.mp hB).1,(abs_le.mp hC).1]

/-- Shared scalar scale in Markov: the sparsity reserve `γ>0`
    alone suffices when the event is only tested on the actual guard. -/
theorem restore_guarded_normalized_annealed_tail
    (keep : ∀ n,PrefixTrace (lowerCommonSteps n)→Bool)
    (f : ∀ n,PrefixTrace (lowerCommonSteps n)→ℝ)
    (hGood : Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=> !keep n w)) atTop (𝓝 0))
    (c K γ : ℝ) (hc : 0<c) (hγ : 0<γ)
    (hMean : ∀ᶠ n : ℕ in atTop,
      mean (restorePrefixLaw n) (fun w=>if keep n w then |f n w| else 0)≤K*(n:ℝ)^(3/2-γ)) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>decide
      (c*(n:ℝ)^(3/2:ℝ)≤|f n w|))) atTop (𝓝 0) := by
  have hPow : Tendsto (fun n : ℕ=>(K/c)*(n:ℝ)^(-γ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (((tendsto_rpow_neg_atTop hγ).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (K/c))
  have H := hGood.add hPow
  rw [zero_add] at H
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    unfold prob
    refine sum_nonneg fun w hw=>mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw) ?_
    unfold bit
    split <;> norm_num)) _ H
  filter_upwards [hMean,eventually_ge_atTop (1:ℕ)] with n hN hn
  have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let t := c*(n:ℝ)^(3/2:ℝ)
  have ht : 0<t := mul_pos hc (Real.rpow_pos_of_pos h0 _)
  refine (weighted_tail_guarded_absolute (restorePrefixLaw n) (keep n)
    (fun w=>t≤|f n w|) (f n) t ht (fun _ _ _ hw=>hw)).trans ?_
  apply add_le_add_right
  calc
    _ ≤ (K*(n:ℝ)^(3/2-γ))/t := div_le_div_of_nonneg_right hN ht.le
    _ = _ := by
      unfold t
      rw [Real.rpow_sub h0,Real.rpow_neg h0.le]
      field_simp [hc.ne',(Real.rpow_pos_of_pos h0 _).ne',(Real.rpow_pos_of_pos h0 γ).ne']

end
end JSP960.TrueFourCycle

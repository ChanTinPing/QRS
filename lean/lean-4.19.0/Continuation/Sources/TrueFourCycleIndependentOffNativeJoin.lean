module

public import TrueFourCycleOriginalMaskSectorJoin
public import TrueFourCycleHigherOffActualForecastGuard
public import BookJointSurvivalNormalizedMax
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Set Finset
open scoped Topology Classical
noncomputable section

/-- The direct-mask theorem already works uniformly in the center. Verify
its admissible interval using the true forecast, not a nominal density. -/
theorem independent_off_direct_qH_debt_small (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε*(n:ℝ)^(3/2:ℝ) <
        nativeDirectLiteralProductDebt n (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)) w)))
      atTop (𝓝 0) := by
  apply native_direct_debt_actual_prefix_center_small 8 ε (by norm_num) hε
  have hB : ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
       (fun w=>decide (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w) ∉
         Set.Icc 0 (nativeDirectDensityEnvelope 8 n))) ≤ 2*(n:ℝ)^(-1:ℝ) := by
    filter_upwards [eventually_higher_off_forecast_gate_tail 2 (by norm_num),
      eventually_ge_atTop (2:ℕ)] with n hF hn
    apply le_trans _ (by simpa only [show -((2:ℝ)-1) = -1 by norm_num] using hF)
    apply BookJointSurvival.prob_mono_on
    intro w hw hBad
    by_contra hKeep
    have hForecast : higherOffActualForecastGood n (host (physicalCompleteGraph n) w)=true := by
      cases h : higherOffActualForecastGood n (host (physicalCompleteGraph n) w) <;> simp_all
    have hCanon := actual_accepted_prefix_host_canonical (physicalCompleteGraph n) w
      (fun e he=>(completeInitial_mem n e.1 e.2).mp he |>.1)
    obtain ⟨hL,hU⟩ := higher_off_native_actual_forecast_window n hn _ hCanon hForecast
    have h0 : 0≤nativePrefixMeanDensity n (host (physicalCompleteGraph n) w) :=
      (by positivity : 0≤(1/2:ℝ)*(n:ℝ)^(-1/2:ℝ)).trans hL
    exact (of_decide_eq_true hBad) ⟨h0,by simpa [nativeDirectDensityEnvelope] using hU⟩
  have hZero := ((tendsto_rpow_neg_atTop (show 0<(1:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul 2
  rw [mul_zero] at hZero
  apply squeeze_zero' _ hB hZero
  exact Filter.Eventually.of_forall (fun n=>by
    unfold prob
    apply Finset.sum_nonneg
    intro w hw
    refine mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw) ?_
    unfold bit
    split <;> norm_num)

theorem independent_off_three_debts_lower_fixed
    (n : ℕ) (w : PrefixTrace (lowerCommonSteps n))
    (Q : Fin n→Fin n→ℝ) (p J c e d : ℝ) :
    let g := host (physicalCompleteGraph n) w
    let q := nativePrefixMeanDensity n g
    let C := 8*nativeC4DensityCapacity n q
    0<C →
    J≤cycleFold (cycleWeight (fun a b=>Q a b-p)) →
    cycleFold (cycleWeight (fun a b=>Q a b-p))-c≤
      cycleFold (cycleWeight (fun a b=>Q a b-q)) →
    cycleFold (cycleWeight (fun a b=>Q a b-q))-e≤
      cycleFold (cycleWeight (fun a b=>nativePrefixTrueMarginal n g a b-q)) →
    nativeDirectLiteralProductDebt n q w≤d →
    (J-c-e-d)/C≤prefixIndependentOffRatio n g := by
  intro g q C hC hJ hCenter hMarg hD
  have hC' : 0<nativeC4DensityCapacity n q := by dsimp [C] at hC; linarith
  have hMask := direct_forecast_mask_lower_for_off_join n w
  have hh := native_independent_off_ge_nominal_private n g Q p c e d hC'
    hCenter hMarg (by linarith only [hMask,hD])
  exact (div_le_div_of_nonneg_right (by linarith only [hJ]) hC.le).trans hh

#print axioms independent_off_direct_qH_debt_small
#print axioms independent_off_three_debts_lower_fixed
end
end JSP960.TrueFourCycle

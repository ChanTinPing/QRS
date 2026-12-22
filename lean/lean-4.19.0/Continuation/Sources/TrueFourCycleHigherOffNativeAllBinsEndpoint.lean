module

public import TrueFourCycleHigherOffNativeAllBins
public import BookJointSurvivalCanonicalFailure
public import BookJointSurvivalNormalizedMax
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity Filter Finset
open scoped Topology Classical
noncomputable section

theorem eventually_higher_off_native_pad :
    ∀ᶠ n : ℕ in atTop,
      0≤higherOffNativePad n ∧ higherOffNativePad n≤(n:ℝ)^(-49/100:ℝ) := by
  have hPad := eventually_shared_c4_padded_corridor (fun n=>(n:ℝ)^(-nativeC4CutA))
    (show 0<nativeC4CutA/4 by have := native_c4_cut_a_pos; positivity)
    (canonical_row_delta_eventual native_c4_cut_a_pos)
  have hAbs := eventual_const_rpow_absorption (c:=(22/5:ℝ))
    (a:=2*sharedCutEta) (b:=(1/50:ℝ)) (by norm_num [sharedCutEta])
  filter_upwards [hPad,hAbs,native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)]
    with n hP hA hD hn
  obtain ⟨_,hDupper,_,_,_,_,_,hWidth,_,_⟩ := hD
  obtain ⟨_,_,hSq⟩ := hP (nativeTerminalWidth n) hWidth
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h0 : 0≤higherOffNativePad n := by
    obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
      (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
    unfold higherOffNativePad paddedPrefixDensity
    apply mul_nonneg (div_nonneg _ _) (Real.exp_pos _).le
    · exact (Real.rpow_pos_of_pos hN _).le.trans hm
    · unfold lowerCommonM₀
      positivity
  refine ⟨h0,?_⟩
  have hh : (n:ℝ)*(higherOffNativePad n)^2 ≤ (n:ℝ)^(1/50:ℝ) := by
    apply (show (n:ℝ)*(higherOffNativePad n)^2≤(11/10:ℝ)*lowerCommonD n from hSq).trans
    exact (mul_le_mul_of_nonneg_left hDupper (by norm_num)).trans (by
      convert hA using 1; ring)
  have hpow : (n:ℝ)*((n:ℝ)^(-49/100:ℝ))^2=(n:ℝ)^(1/50:ℝ) := by
    calc
      _ = (n:ℝ)^(1:ℝ)*((n:ℝ)^(-49/100:ℝ)*(n:ℝ)^(-49/100:ℝ)) := by
        rw [Real.rpow_one,pow_two]
      _ = _ := by rw [←Real.rpow_add hN,←Real.rpow_add hN]; norm_num
  rw [←hpow] at hh
  exact (sq_le_sq₀ h0 (by positivity)).mp ((mul_le_mul_iff_right₀ hN).mp hh)

theorem higher_off_actual_native_keep_negligible :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=> !higherOffNativeKeep n w)) atTop (𝓝 0) := by
  have hB : ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun w=> !higherOffNativeKeep n w) ≤ 3*(n:ℝ)^(-1:ℝ) := by
    filter_upwards [eventually_native_c4_strong_bad 1 (by norm_num),
      eventually_higher_off_forecast_gate_tail 2 (by norm_num)] with n hT hF
    let T := physicalCompleteOffers n
    let H := lowerCommonSteps n
    let g := physicalCompleteGraph n
    let F (w : PrefixTrace H) := !higherOffActualForecastGood n (host g w)
    let G (w : PrefixTrace H) := !decide (traceGood (nativeC4Strong n) 0 g w)
    have hRank := rank_accepted_prefix_probability T H g (Finset.nodup_toList _) G
    have hG : prob (prefixLaw T H g) G≤(n:ℝ)^(-1:ℝ) := by
      rw [←hRank]
      exact hT
    have hOr := finite_prob_or_bound (prefixLaw T H g) G F
    have hh : (fun w=> !higherOffNativeKeep n w)=(fun w=>G w || F w) := by
      ext w
      simp [higherOffNativeKeep,G,F,g,Bool.not_and]
    rw [hh]
    have hF' : prob (prefixLaw T H g) F≤2*(n:ℝ)^(-1:ℝ) := by
      simpa [T,H,g,F, show (1:ℝ)-2 = -1 by norm_num, show -(2-1:ℝ)=-1 by norm_num] using hF
    exact hOr.trans (by linarith)
  have hZero := ((tendsto_rpow_neg_atTop (show 0<(1:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul 3
  rw [mul_zero] at hZero
  apply squeeze_zero' _ hB hZero
  exact Filter.Eventually.of_forall (fun n=>by
    unfold prob
    apply Finset.sum_nonneg
    intro w hw
    apply mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw)
    unfold bit
    split <;> norm_num)

/-- Original accepted prefix, exact conditional terminal density and any
fixed negative threshold. No supplied clock or process probability bound. -/
theorem higher_off_native_normalized_lower_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixHigherOffNormalized n (host (physicalCompleteGraph n) w)< -ε)))
      atTop (𝓝 0) := by
  apply higher_off_actual_normalized_of_paid_numerator higherOffNativeKeep
    higher_off_actual_native_keep_negligible
    (eventually_higher_off_native_numerator_from_pad eventually_higher_off_native_pad) _ _ ε hε
  · exact Filter.Eventually.of_forall (fun n w _ => by
      apply actual_accepted_prefix_host_canonical
      intro e he
      exact (completeInitial_mem n e.1 e.2).mp he |>.1)
  · intro n w hw
    simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hw
    exact hw.2

#print axioms higher_off_native_normalized_lower_tail
end
end JSP960.TrueFourCycle

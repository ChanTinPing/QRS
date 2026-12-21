module

public import TrueFourCycleIndependentOffShortSoleAliasActualWheelCorridor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Same integer cutoff and intersection guard, without any external
wheel count hypothesis or δ correction. The error in stopped seed
spread is absorbed once for each fixed arm-length type. -/
theorem off_short_alias_actual_fixed_wheel_width (u : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ shared : Bool,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>∑ q∈offShortAliasFixedLiveWheelBank N u shared,
          hostSeedIndicator (offShortAliasFixedSeed N u shared q) G)
        i 0 (physicalCompleteGraph N)≤2*((N:ℝ)*h^u) := by
  let κ := offDeepEta
  let a := offDeepA
  have hk : 0<2*κ := by unfold κ; norm_num [offDeepEta]
  have ha : 0<a := by unfold a; norm_num [offDeepA]
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := ((off_short_log_mulgap_small a ha).const_mul 4).add
    (((tendsto_rpow_neg_atTop hk).comp hCast).const_mul ((2*u:ℕ):ℝ))
  have hm := ((tendsto_rpow_neg_atTop (show 0<(1/2:ℝ) by norm_num)).comp hCast).const_mul 3
  have hSmall := ((ht.add hm).const_mul ((2*u:ℕ):ℝ))
  simp only [mul_zero,add_zero] at hSmall
  filter_upwards [hSmall.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ)<2)),
    off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hSmall hEnd hN
  intro i hi shared h
  let m₀ := lowerCommonM₀ N
  let m := m₀-3*(i:ℝ)
  let K := (N:ℝ)/m₀^2
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hi' : i≤actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  have hM1 : 1≤ m := by
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi
    unfold m m₀
    linarith only [hEnd.1,hiR]
  have hM : 0< m := by linarith
  have hm0 : 0< m₀ := by unfold m at hM; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hK : 0<K := by unfold K; positivity
  have hH : h=(N:ℝ)*(m/m₀)^2 := by rfl
  have hD : K*m^2=h := by rw [hH]; unfold K; field_simp [hm0.ne']
  obtain ⟨_,_,hLo,hUp⟩ := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi'
  change (N:ℝ)^(2*κ)≤h at hLo
  have hPos : 0≤h := (Real.rpow_nonneg hN0.le _).trans hLo
  have hCut := (integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hN).1
  have hMbig : (N:ℝ)^(1/2:ℝ)≤ m := by
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi
    change (N:ℝ)^(1/2:ℝ) ≤ m₀-3*(lowerCommonSteps N:ℝ) at hCut
    exact hCut.trans (by unfold m; linarith only [hiR])
  have hLog : Real.log m₀-Real.log m≤2*Real.log (N:ℝ) := by
    have hLog₀ := Real.log_le_log hm0 hEnd.2
    rw [Real.log_pow] at hLog₀
    have hLog₁ := Real.log_nonneg hM1
    norm_num at hLog₀
    linarith
  have hErr : Real.exp (((2*u:ℕ):ℝ)*
      (2*(N:ℝ)^(-a)*(Real.log m₀-Real.log m)+((2*u:ℕ):ℝ)/(K*m^2)+3/m))≤2 := by
    refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (show (0:ℝ)<2 by norm_num))
    change ((2*u:ℕ):ℝ) * (4*(Real.log (N:ℝ)*(N:ℝ)^(-a)) +
      ((2*u:ℕ):ℝ)*(N:ℝ)^(-(2*κ)) + 3*(N:ℝ)^(-(1/2:ℝ))) ≤ Real.log 2 at hSmall
    refine le_trans ?_ hSmall
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hD]
    have h₁ := mul_le_mul_of_nonneg_left hLog (show 0≤2*(N:ℝ)^(-a) by positivity)
    have h₂ := div_le_div_of_nonneg_left (show 0≤((2*u:ℕ):ℝ) by positivity)
      (Real.rpow_pos_of_pos hN0 _) hLo
    have h₃ := div_le_div_of_nonneg_left (show (0:ℝ)≤3 by norm_num) (Real.rpow_pos_of_pos hN0 _) hMbig
    rw [div_eq_mul_inv ((2*u:ℕ):ℝ) ((N:ℝ)^(2*κ)),←Real.rpow_neg hN0.le] at h₂
    rw [div_eq_mul_inv 3 ((N:ℝ)^(1/2:ℝ)),←Real.rpow_neg hN0.le] at h₃
    nlinarith only [h₁,h₂,h₃]
  have hBank := off_short_alias_true_stopped_fixed_wheel_count N i u shared
    (offShortReleaseGood N) ((N:ℝ)^(-a)) K (by positivity) hK hM
    (off_short_alias_actual_wheel_corridor N hN hEnd.1)
  refine hBank.trans ?_
  rw [←hH]
  exact mul_le_mul_of_nonneg_right hErr (mul_nonneg hN0.le (pow_nonneg hPos _))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

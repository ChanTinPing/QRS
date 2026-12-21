module

public import TrueFourCycleEffectiveOccupiedChordGrowingSpread
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1200000 in
theorem effective_growing_chord_wheel_native_prefix_mean {A a : ℝ} (hA : 0 ≤ A) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, ((2*(r+3)+1:ℕ):ℝ) ≤ A*(Real.log (N:ℝ))^2 →
      let H := lowerCommonSteps N
      let m₀ := lowerCommonM₀ N
      let p := (m₀-3*(H:ℝ))/m₀
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (effectiveCountChordedWheels N r) H 0 (physicalCompleteGraph N) ≤
          2*((r+3:ℕ):ℝ)^2*(N:ℝ)*(lowerCommonD N)^(r+3)*p := by
  have he₀ : 0≤sharedCutEta := by norm_num [sharedCutEta]
  have he₁ : sharedCutEta≤1/2 := by norm_num [sharedCutEta]
  have heP : (0:ℝ)<2*sharedCutEta := by norm_num [sharedCutEta]
  have hPar := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (effective_log_squared_prefix_spread_numeric hA ha heP)
  filter_upwards [hPar,eventually_ge_atTop (12:ℕ)] with N hNum hN r hr H m₀ p
  let m := m₀-3*(H:ℝ)
  let Y := (N:ℝ)^(2*sharedCutEta)
  let δ := (N:ℝ)^(-a)
  let cap : ℕ := 2*(r+3)+1
  let E := uniformSpreadMultiplier cap H Y δ m₀
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := zero_lt_one.trans_le hN1
  have hCorr := wheel_integerCut_corridor hN he₀ he₁ H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : (N:ℝ)/4 ≤ m := by
    have h : (N:ℝ)^(1:ℝ)≤(N:ℝ)^(3/2+sharedCutEta) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [Real.rpow_one] at h
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans hCorr.1
  have hmP : 0 < m := (div_pos hN0 (by norm_num)).trans_le hm
  have hm₀ : m₀ ≤ (N:ℝ)^2 := by
    unfold m₀
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    exact_mod_cast Nat.choose_le_pow N 2
  obtain ⟨hLoss,hS⟩ := hNum cap m₀ m hr hm hCorr.2.1 hm₀
  have hp : 0≤p := div_nonneg hmP.le (hmP.le.trans hCorr.2.1)
  have hSpread := uniform_spread_from_tracking (physicalCompleteOffers N) (t4ActualGood N a)
    (physicalCompleteGraph N) cap H m₀ Y δ hmP (Real.rpow_pos_of_pos hN0 _) (by unfold δ; positivity)
    hLoss (t4_actual_good_rows N hN a)
  have h := effective_chorded_wheels_guarded_mean_of_spread N r _ _ _ H hp
    (Real.exp_nonneg _) (fun F hF=>hSpread F (le_of_eq hF))
  have hCal : lowerCommonD N=(N:ℝ)*p^2 := by
    rw [lowerCommonD_matches_wheelDensity,←lowerCommonM₀_matches_completeMass]
    rfl
  rw [←hCal] at h
  refine h.trans ?_
  have hD : 0≤lowerCommonD N := by rw [hCal]; positivity
  gcongr

#print axioms effective_growing_chord_wheel_native_prefix_mean
end
end JSP960.TrueFourCycle


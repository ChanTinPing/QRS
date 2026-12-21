module

public import BookSingleSurvivalIntegerCut
public import BookSingleSurvivalPrefixMultiplierRates
public import BookSingleSurvivalActualNormalizedFirst
@[expose] public section

/-! # The actual integer polynomial cut meets the lower numerical hypotheses -/
namespace JSP960.BookSingleSurvival.ActualCutRates
open Filter Topology
open JSP960.CodegreeAsymptotic IntegerCut PrefixMultiplierRates ThinCutAsymptotic
open SpreadFromGuard ActualNormalizedFirst PrefixCompletion OffPathEnvelope
open scoped Topology
noncomputable section


theorem actual_cut_spread_loss_tendsto_zero {b : ℝ} (hb : 0 < b)
    (Ymin deltaTrack : ℕ → ℝ)
    (hY : ∀ᶠ n : ℕ in atTop, (n:ℝ)^b ≤ Ymin n)
    (hTrack : ∀ᶠ n : ℕ in atTop, 0 ≤ deltaTrack n ∧ deltaTrack n ≤ ((n:ℝ)^b)⁻¹) :
    Tendsto (fun n => spreadLoss (6*witnessDepth n+5) (Ymin n) (deltaTrack n)) atTop (𝓝 0) := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hInv : Tendsto (fun n : ℕ => ((n:ℝ)^b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  have hlogReal := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hb).tendsto_div_nhds_zero
  have hlogSq : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^2/(n:ℝ)^b) atTop (𝓝 0) := by
    have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hComp := hlogReal.comp hCast
    simp only [Function.comp_def,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hComp
    exact hComp
  have hU := (hInv.const_mul 2).add (hlogSq.const_mul ((17:ℝ)/2))
  simp only [mul_zero,add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [hY,hTrack,eventually_ge_atTop (1:ℕ)] with n hy hd hn
    have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hYp := (Real.rpow_pos_of_pos hnp b).trans_le hy
    have ht := hd.1
    unfold spreadLoss
    positivity
  · filter_upwards [hY,hTrack,eventually_ge_atTop (1:ℕ),hlog.eventually_ge_atTop (1:ℝ)] with n hy hd hn hl
    have hc := witness_cap_polylog hl
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hP := Real.rpow_pos_of_pos hn' b
    have hYp := hP.trans_le hy
    have hInv' : (Ymin n)⁻¹ ≤ ((n:ℝ)^b)⁻¹ := (inv_le_inv₀ hYp hP).2 hy
    unfold spreadLoss
    rw [←div_div,div_eq_mul_inv _ (Ymin n)]
    have hCap := mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num : 0 ≤ (2:ℝ))) hInv'
      (show 0 ≤ (Ymin n)⁻¹ by positivity) (by positivity)
    have ht := add_le_add (mul_le_mul_of_nonneg_left hd.2 (by norm_num : 0 ≤ (2:ℝ))) hCap
    convert ht using 1; ring


/-- All lower first-moment numerical choices are now fixed: cutoff by
integer accepted count, depth ceil(log² n), expected codegree from
the actual retained density, and separate track/pool/cavity errors.
The hypotheses concern the real common guard, not its arithmetic. -/
theorem cut_numeric_errors_vanish {c eta b : ℝ} (hc : 0 < c) (he : 0 < eta)
    (hThin : 55*eta < (1:ℝ)/2) (hb : 0 < b) (hbEta : b ≤ 2*eta)
    (Ymin deltaTrack deltaPool eps commonBad : ℕ → ℝ)
    (hY : ∀ᶠ n : ℕ in atTop, (n:ℝ)^b ≤ Ymin n)
    (hTrack : ∀ᶠ n : ℕ in atTop, 0 ≤ deltaTrack n ∧ deltaTrack n ≤ ((n:ℝ)^b)⁻¹)
    (hPool : ∀ᶠ n : ℕ in atTop, 0 ≤ deltaPool n ∧ deltaPool n ≤ ((n:ℝ)^b)⁻¹)
    (hEps : ∀ᶠ n : ℕ in atTop, 0 ≤ eps n ∧ eps n ≤ ((n:ℝ)^b)⁻¹)
    (hBad : Tendsto commonBad atTop (𝓝 0)) :
    let k := tipCount c
    let d := witnessDepth
    let m₀ := fun n : ℕ => (n.choose 2:ℝ)
    let cap := fun n => 6*d n+5
    let s := actualCut eta
    let D := actualCodegreeTarget eta
    let W := fun n => lowWitnessBudget (cap n) (s n) (k n)
      (m₀ n) (Ymin n) (deltaTrack n) (deltaPool n) (D n)
    Tendsto W atTop (𝓝 0) ∧
    Tendsto (fun n => actualLowerError (k n) (D n) (deltaPool n) (eps n) (commonBad n) (W n)) atTop (𝓝 0) ∧
    Tendsto (fun n => spreadLoss (cap n) (Ymin n) (deltaTrack n)) atTop (𝓝 0) ∧
    ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, longBudget (D n) K (d n) ≤ actualFraction eta n := by
  intro k d m₀ cap s D W
  have hEta : eta ≤ (1:ℝ)/2 := by linarith
  have hbHalf : b ≤ (1:ℝ)/2 := by linarith
  let R := fun n => Real.exp ((k n:ℝ)*deltaPool n)
  let S := fun n => uniformSpreadMultiplier (cap n) (s n) (Ymin n) (deltaTrack n) (m₀ n)
  have hR : Tendsto R atTop (𝓝 1) := completion_multiplier_tendsto_one hc hb deltaPool hPool
  have hS : Tendsto S atTop (𝓝 1) := by
    apply uniform_spread_multiplier_tendsto_one hb cap s Ymin deltaTrack m₀ 17 (1/2) (by norm_num)
    filter_upwards [eventually_ge_atTop (12:ℕ),hY,hTrack,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)] with n hn hY' ht hl
    obtain ⟨hm,h0,h1⟩ := integer_cut_log_and_edges he.le hEta hn
    have hMpow : (n:ℝ)^b ≤ (n:ℝ)^((1:ℝ)/2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hbHalf
    exact ⟨witness_cap_polylog hl,hY',hMpow.trans hm,ht.1,ht.2,h0,h1⟩
  have hRB := hR.eventually (Iio_mem_nhds (show (1:ℝ)<2 by norm_num))
  have hSB := hS.eventually (Iio_mem_nhds (show (1:ℝ)<2 by norm_num))
  have hW : Tendsto W atTop (𝓝 0) := by
    change Tendsto (fun n => 8*R n*baseBudget (D n)*S n*actualFraction eta n*(k n:ℝ)^2) atTop (𝓝 0)
    apply thin_cut_scored_budget_vanishes hc he.le hThin D (actualFraction eta) R S 2 2 (by norm_num)
    filter_upwards [eventually_ge_atTop (12:ℕ),hRB,hSB] with n hn hr hs
    obtain ⟨hpl,hpu,hDl,hDu⟩ := integer_cut_polynomial_corridor he.le hEta hn
    have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hP := (Real.rpow_pos_of_pos hnp (eta-(1:ℝ)/2)).le.trans hpl
    exact ⟨(Real.rpow_nonneg hnp.le _).trans hDl,hDu,hP,hpu,Real.exp_nonneg _,hr.le,Real.exp_nonneg _,hs.le⟩
  have hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)^b ≤ D n := by
    filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
    have hN : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact (Real.rpow_le_rpow_of_exponent_le hN hbEta).trans
      (integer_cut_polynomial_corridor he.le hEta hn).2.2.1
  exact ⟨hW,combined_lower_error_vanishes hc hb D deltaPool eps commonBad W
    hD hPool hEps hBad hW,actual_cut_spread_loss_tendsto_zero hb Ymin deltaTrack hY hTrack,
    fun K => eventual_integer_cut_long_budget he.le hEta K⟩

end
end JSP960.BookSingleSurvival.ActualCutRates


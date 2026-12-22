module

public import BookJointSurvivalIntegerPadded
public import TrueFourCycleInducedTracker
@[expose] public section

/-! Spread padding and live-row calibration use the same accepted
integer handoff. All widths up to n^(1/500) are allowed; this is not
limited by the logarithmic number of book spokes. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline Filter
open scoped Topology

theorem eventually_shared_c4_padded_corridor (δ : ℕ → ℝ) {u : ℝ} (hu : 0 < u)
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop, ∀ cap : ℕ, (cap:ℝ) ≤ (n:ℝ)^(1/500:ℝ) →
      let p := paddedPrefixDensity cap (lowerCommonSteps n) n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
      inducedSpreadLoss cap n (lowerCommonP n) (δ n) (lowerCommonEll n) ≤ 1 ∧
      2 ≤ lowerCommonD n ∧
      (n:ℝ)*p^2 ≤ (11/10:ℝ)*lowerCommonD n := by
  let b := min u sharedCutEta
  let τ := min (1:ℝ) (Real.log (11/10:ℝ)/2)
  have hEta0 := sharedCutEta_lower_admissible.1
  have hEta1 : sharedCutEta ≤ (1:ℝ)/2 := by norm_num [sharedCutEta]
  have hb : 0 < b := lt_min hu hEta0
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  have hδRate := ((log_nat_pow_div_rpow_zero 3 hb).const_mul (13+2*(1728:ℝ)))
  rw [mul_zero] at hδRate
  have hξSmall := hδRate.eventually_lt_const hτ
  have hP := (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/2-sharedCutEta by norm_num [sharedCutEta])).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hPT := hP.const_mul (2:ℝ)
  rw [mul_zero] at hPT
  have hP1 := hPT.eventually_lt_const (Real.exp_pos (-1))
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (1:ℝ)
  have hDB := ((tendsto_rpow_atTop (show 0 < 2*sharedCutEta from by linarith)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (2:ℝ)
  filter_upwards [hδ,hξSmall,hP1,hLog,hDB,eventually_ge_atTop (12:ℕ)]
    with n hδn hSmallN hPN hLN hDBN hn
  intro cap hcap
  dsimp
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLn : 1 ≤ Real.log (n:ℝ) := hLN
  obtain ⟨hM,_,hLogCut⟩ := integer_cut_log_and_edges hEta0.le hEta1 hn
  obtain ⟨hp,pHi,hD,_⟩ := integer_cut_polynomial_corridor hEta0.le hEta1 hn
  let m := lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ)
  let p := lowerCommonP n
  let L := Real.log (lowerCommonM₀ n)-Real.log m
  let ξ := paddedSpreadExponent cap (lowerCommonSteps n) n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  have hm : 0 < m := (Real.rpow_pos_of_pos hn0 _).trans_le hM
  have hm₀ : 0 < lowerCommonM₀ n := by dsimp [m] at hm; linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)]
  have hp' : 0 < p := div_pos hm hm₀
  have he : 0 ≤ lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hbU : b ≤ u := min_le_left ..
  have hbE : b ≤ sharedCutEta := min_le_right ..
  have hL : L ≤ Real.log (n:ℝ) := hLogCut.trans (by linarith)
  have hδB : δ n ≤ ((n:ℝ)^b)⁻¹ := by
    rw [← Real.rpow_neg hn0.le]
    exact hδn.2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hPn : (n:ℝ)^((1/500:ℝ)+b) ≤ n*p := by
    calc
      _ ≤ (n:ℝ)^(1+(sharedCutEta-1/2)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = (n:ℝ)*(n:ℝ)^(sharedCutEta-1/2) := by rw [Real.rpow_add hn0,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hn0.le
  have hDn : (n:ℝ)^b ≤ n*p^2 :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans hD
  have hMn : (n:ℝ)^b ≤ m := (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans hM
  have hξ := padded_spread_rate_at cap (lowerCommonSteps n)
    hLn hn0 hm hδn.1 he (by norm_num : (0:ℝ) ≤ 1728) hL hcap hδB
    (show lowerCommonEll n ≤ 1728*(Real.log (n:ℝ))^2 from le_rfl) hPn hDn hMn
  have hξτ : ξ ≤ τ := hξ.2.trans (by simpa only [mul_div_assoc] using hSmallN.le)
  have hPL : p ≤ Real.exp (-1) := by
    have pu : p ≤ 2*(n:ℝ)^(-(1/2-sharedCutEta)) := by
      rw [show -(1/2-sharedCutEta) = sharedCutEta-(1/2) by ring,
        Real.rpow_sub hn0]
      change p ≤ _ at pHi
      simpa only [div_eq_mul_inv,mul_assoc] using pHi
    apply pu.trans
    have hpN' : 2*(n:ℝ)^(-(1/2-sharedCutEta)) < Real.exp (-1) := by simpa using hPN
    exact hpN'.le
  have hL₁ : 1 ≤ L := by
    have hl := Real.log_le_log hp' hPL
    rw [Real.log_exp] at hl
    change Real.log (m/lowerCommonM₀ n) ≤ -1 at hl
    rw [Real.log_div hm.ne' hm₀.ne'] at hl
    unfold L
    linarith
  let e := inducedSpreadLoss cap n p (δ n) (lowerCommonEll n)
  have he0 : 0 ≤ e := inducedLoss_nonneg cap hn0 hp' hδn.1 he
  have he1 : e ≤ ξ := by
    change e ≤ e*L + 3/m
    have heProd : e ≤ e*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL₁ he0
    exact heProd.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨he1.trans (hξτ.trans (min_le_left ..)),hDBN.trans hD,?_⟩
  change (n:ℝ)*(p*Real.exp ξ)^2 ≤ (11/10:ℝ)*(n*p^2)
  rw [mul_pow,← mul_assoc,← Real.exp_natCast_mul]
  have htime : (2:ℝ)*ξ ≤ Real.log (11/10:ℝ) := by
    linarith [hξτ.trans (min_le_right (1:ℝ) (Real.log (11/10:ℝ)/2))]
  have hExp := Real.exp_le_exp.mpr htime
  rw [Real.exp_log (by norm_num : 0 < (11/10:ℝ))] at hExp
  norm_num [mul_comm] at hExp ⊢
  exact (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ (n:ℝ)*p^2)).trans_eq (mul_comm _ _)

end JSP960.TrueFourCycle

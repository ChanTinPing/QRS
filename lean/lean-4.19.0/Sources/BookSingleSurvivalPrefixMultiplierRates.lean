module

public import BookSingleSurvivalThinCutAsymptotic
public import BookSingleSurvivalSpreadFromGuard
@[expose] public section

/-! # Shared good-prefix multipliers are bounded, in fact tend to one -/
namespace JSP960.BookSingleSurvival.PrefixMultiplierRates
open Filter Topology
open JSP960.CodegreeAsymptotic ThinCutAsymptotic SpreadFromGuard
open scoped Topology
noncomputable section

theorem completion_multiplier_tendsto_one {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (delta : ℕ → ℝ)
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ delta n ∧ delta n ≤ ((n:ℝ)^b)⁻¹) :
    Tendsto (fun n => Real.exp ((tipCount c n:ℝ)*delta n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => (tipCount c n:ℝ)*delta n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tip_square_div_rpow_vanishes hc hb) ?_ ?_
    · filter_upwards [hδ] with n h
      exact mul_nonneg (Nat.cast_nonneg _) h.1
    · filter_upwards [hδ] with n h
      have hk : (tipCount c n:ℝ) ≤ (tipCount c n:ℝ)^2 := by
        rcases Nat.eq_zero_or_pos (tipCount c n) with hZ|hP
        · simp [hZ]
        · have h1 : (1:ℝ) ≤ (tipCount c n:ℝ) := by exact_mod_cast hP
          nlinarith
      calc
        _ ≤ (tipCount c n:ℝ)*((n:ℝ)^b)⁻¹ := mul_le_mul_of_nonneg_left h.2 (by positivity)
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hk (by positivity)
  rw [← Real.exp_zero]
  exact Real.continuous_exp.continuousAt.tendsto.comp ht

theorem uniform_spread_multiplier_tendsto_one {b : ℝ} (hb : 0 < b)
    (cap steps : ℕ → ℕ) (Ymin delta m₀ : ℕ → ℝ) (C L : ℝ)
    (hC : 0 ≤ C)
    (hSize : ∀ᶠ n : ℕ in atTop,
      (cap n:ℝ) ≤ C*(Real.log (n:ℝ))^2 ∧
      (n:ℝ)^b ≤ Ymin n ∧ (n:ℝ)^b ≤ m₀ n-3*(steps n:ℝ) ∧
      0 ≤ delta n ∧ delta n ≤ ((n:ℝ)^b)⁻¹ ∧
      0 ≤ Real.log (m₀ n)-Real.log (m₀ n-3*(steps n:ℝ)) ∧
      Real.log (m₀ n)-Real.log (m₀ n-3*(steps n:ℝ)) ≤ L*Real.log (n:ℝ)) :
    Tendsto (fun n => uniformSpreadMultiplier (cap n) (steps n) (Ymin n) (delta n) (m₀ n))
      atTop (𝓝 1) := by
  let q (n : ℕ) := spreadLoss (cap n) (Ymin n) (delta n)
  let m (n : ℕ) := m₀ n-3*(steps n:ℝ)
  let a (n : ℕ) := (cap n:ℝ)*(q n*(Real.log (m₀ n)-Real.log (m n))+3/m n)
  let W := C*((2+C/2)*L+3)
  have hLogReal := (isLittleO_log_rpow_rpow_atTop (5:ℝ) hb).tendsto_div_nhds_zero
  have hLog : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^5/(n:ℝ)^b) atTop (𝓝 0) := by
    have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hComp := hLogReal.comp hCast
    simp only [Function.comp_def,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hComp
    exact hComp
  have hVal : Tendsto a atTop (𝓝 0) := by
    have hBound := hLog.const_mul W
    rw [mul_zero] at hBound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound ?_ ?_
    · filter_upwards [hSize,eventually_ge_atTop (1:ℕ)] with n h hs
      have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hY := (Real.rpow_pos_of_pos hn b).trans_le h.2.1
      have hm := (Real.rpow_pos_of_pos hn b).trans_le h.2.2.1
      have hd := h.2.2.2.1
      have he := h.2.2.2.2.2.1
      change 0 ≤ Real.log (m₀ n)-Real.log (m n) at he
      unfold a q spreadLoss
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
        (mul_nonneg (by positivity) he) (by positivity))
    · filter_upwards [hSize,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ),
        eventually_ge_atTop (1:ℕ)] with n h hz hn
      obtain ⟨hc,hY,hm,hd,hδ,hl0,hl⟩ := h
      have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      let l := Real.log (n:ℝ)
      let f := ((n:ℝ)^b)⁻¹
      have hl' : 1 ≤ l := hz
      have hl1 : 0 ≤ l := by linarith
      have hf : 0 ≤ f := by unfold f; positivity
      have hP := Real.rpow_pos_of_pos hn' b
      have hInvY : (Ymin n)⁻¹ ≤ f := (inv_le_inv₀ (hP.trans_le hY) hP).2 hY
      have hInvM : (m n)⁻¹ ≤ f := (inv_le_inv₀ (hP.trans_le hm) hP).2 hm
      have hQ : q n ≤ (2+C/2)*l^2*f := by
        have hc' : (cap n:ℝ)/(2*Ymin n) ≤ (C*l^2/2)*f := by
          rw [←div_div,div_eq_mul_inv _ (Ymin n)]
          have hYp := hP.trans_le hY
          exact mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num)) hInvY (by positivity) (by positivity)
        have hδ' : 2*delta n ≤ 2*l^2*f := by
          have hh : f ≤ l^2*f := by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (one_le_pow₀ hl') hf
          have hi := mul_le_mul_of_nonneg_left (hδ.trans hh) (by norm_num : 0 ≤ (2:ℝ))
          simpa only [mul_assoc] using hi
        unfold q spreadLoss
        exact (add_le_add hδ' hc').trans_eq (by ring)
      have hQ0 : 0 ≤ q n := by
        have hY := hP.trans_le hY
        unfold q spreadLoss
        positivity
      have hh := mul_le_mul hQ hl hl0 (show 0 ≤ (2+C/2)*l^2*f by positivity)
      have hR : 3/m n ≤ 3*(l^3*f) := by
        have hff := mul_le_mul_of_nonneg_right (one_le_pow₀ hl' (n:=3)) hf
        simp only [one_mul] at hff
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hInvM.trans hff) (by norm_num)
      have hFinal := add_le_add hh hR
      have hZero : 0 ≤ q n*(Real.log (m₀ n)-Real.log (m n))+3/m n := by
        have hm' : 0 < m n := hP.trans_le hm
        unfold m at hm'
        unfold m
        positivity
      have hFinal' := mul_le_mul hc hFinal hZero (by positivity)
      change _ ≤ W*(l^5/(n:ℝ)^b)
      convert hFinal' using 1
      unfold f W l
      ring
  rw [← Real.exp_zero]
  change Tendsto (Real.exp ∘ a) atTop (𝓝 (Real.exp 0))
  exact Real.continuous_exp.continuousAt.tendsto.comp hVal

end
end JSP960.BookSingleSurvival.PrefixMultiplierRates


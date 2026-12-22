module

public import BookSingleSurvivalPrefixMultiplierRates
@[expose] public section
namespace JSP960.BookSingleSurvival.PrefixMultiplierRates
open Filter Topology
open JSP960.CodegreeAsymptotic ThinCutAsymptotic SpreadFromGuard
open scoped Topology
noncomputable section

def uniformSpreadExponent (cap steps : ℕ) (Ymin delta m₀ : ℝ) : ℝ :=
  (cap:ℝ)*(spreadLoss cap Ymin delta*(Real.log m₀-Real.log (m₀-3*(steps:ℝ)))+3/(m₀-3*(steps:ℝ)))

theorem uniform_spread_exponent_log_power {b : ℝ}
    (cap steps : ℕ → ℕ) (Ymin delta m₀ : ℕ → ℝ) (C L : ℝ)
    (hC : 0 ≤ C)
    (hSize : ∀ᶠ n : ℕ in atTop,
      (cap n:ℝ) ≤ C*(Real.log (n:ℝ))^2 ∧
      (n:ℝ)^b ≤ Ymin n ∧ (n:ℝ)^b ≤ m₀ n-3*(steps n:ℝ) ∧
      0 ≤ delta n ∧ delta n ≤ ((n:ℝ)^b)⁻¹ ∧
      0 ≤ Real.log (m₀ n)-Real.log (m₀ n-3*(steps n:ℝ)) ∧
      Real.log (m₀ n)-Real.log (m₀ n-3*(steps n:ℝ)) ≤ L*Real.log (n:ℝ)) :
    ∃ W : ℝ,0≤W ∧ ∀ᶠ n : ℕ in atTop,
      0≤uniformSpreadExponent (cap n) (steps n) (Ymin n) (delta n) (m₀ n) ∧
      uniformSpreadExponent (cap n) (steps n) (Ymin n) (delta n) (m₀ n)≤
        W*((Real.log (n:ℝ))^5/(n:ℝ)^b) := by
  let q (n : ℕ) := spreadLoss (cap n) (Ymin n) (delta n)
  let m (n : ℕ) := m₀ n-3*(steps n:ℝ)
  let a (n : ℕ) := (cap n:ℝ)*(q n*(Real.log (m₀ n)-Real.log (m n))+3/m n)
  let W := C*((2+C/2)*L+3)

  have hL : 0≤L := by
    have h := hSize.and ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ))
    obtain ⟨n,hN,hLog⟩ := h.exists
    have hProd : 0≤L*Real.log (n:ℝ) := hN.2.2.2.2.2.1.trans hN.2.2.2.2.2.2
    change 1≤Real.log (n:ℝ) at hLog
    exact nonneg_of_mul_nonneg_left hProd (by linarith)
  have hW : 0≤W := by unfold W; positivity
  refine ⟨W,hW,Filter.Eventually.and ?_ ?_⟩
  · filter_upwards [hSize,eventually_ge_atTop (1:ℕ)] with n h hs
    have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hY := (Real.rpow_pos_of_pos hn b).trans_le h.2.1
    have hm := (Real.rpow_pos_of_pos hn b).trans_le h.2.2.1
    have hd := h.2.2.2.1
    have he := h.2.2.2.2.2.1
    change 0 ≤ Real.log (m₀ n)-Real.log (m n) at he
    unfold uniformSpreadExponent spreadLoss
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
    · rfl
    · unfold f W l
      ring

end
end JSP960.BookSingleSurvival.PrefixMultiplierRates


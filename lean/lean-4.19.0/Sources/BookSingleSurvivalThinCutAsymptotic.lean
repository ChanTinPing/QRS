module

public import BookSingleSurvivalThinCutNumerics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import CodegreeAsymptotic
@[expose] public section

/-! # Any strictly thin polynomial cut pays the aggregate lower witness loss -/
namespace JSP960.BookSingleSurvival.ThinCutAsymptotic
open Filter Topology
open JSP960.CodegreeAsymptotic
open PrefixCompletion ThinCutNumerics OffPathEnvelope
open scoped Topology
noncomputable section

theorem tip_square_div_rpow_vanishes {c beta : ℝ} (hc : 0 < c) (hb : 0 < beta) :
    Tendsto (fun n : ℕ => (tipCount c n:ℝ)^2/(n:ℝ)^beta) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hb).tendsto_div_nhds_zero
  have hLog : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^2/(n:ℝ)^beta) atTop (𝓝 0) := by
    have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hComp := hh.comp hCast
    simp only [Function.comp_def,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hComp
    exact hComp
  have hk := (tipCount_div_log hc).eventually (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLog ?_ ?_
  · exact Filter.Eventually.of_forall (fun n => by positivity)
  · filter_upwards [hk, eventually_ge_atTop (2:ℕ)] with n hkn hn
    have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hl := Real.log_pos hn'
    have hkk : (tipCount c n:ℝ) ≤ Real.log (n:ℝ) := by
      have h := (div_lt_iff₀ hl).mp hkn
      simpa only [one_mul] using h.le
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkk 2) (by positivity)

/-- With D≤4 n^(2 eta) and p≤2 n^(eta−1/2), the entire lower
witness budget vanishes for any 0<eta<1/110. R and S are the bounded
completion and prefix-spread multipliers, not hidden independence
assumptions. This proves the actual n-exponent of this one-book
bound; it does not certify the shared guard. -/
theorem thin_cut_scored_budget_vanishes {c eta : ℝ} (hc : 0 < c) (hEta : 0 ≤ eta)
    (hThin : 55*eta < (1:ℝ)/2)
    (D p R S : ℕ → ℝ) (Rmax Smax : ℝ) (hRmax : 0 ≤ Rmax)
    (hSize : ∀ᶠ n : ℕ in atTop, 0 ≤ D n ∧ D n ≤ 4*((n:ℝ)^eta)^2 ∧
      0 ≤ p n ∧ p n ≤ 2*(n:ℝ)^eta/(n:ℝ)^((1:ℝ)/2) ∧
      0 ≤ R n ∧ R n ≤ Rmax ∧ 0 ≤ S n ∧ S n ≤ Smax) :
    Tendsto (fun n => 8*R n*baseBudget (D n)*S n*p n*(tipCount c n:ℝ)^2) atTop (𝓝 0) := by
  let C := (16 * ((64:ℝ)/((3:ℝ)/4)^2 * (9:ℝ)^27 + 17))
  let beta := (1:ℝ)/2-55*eta
  have hb : 0 < beta := by unfold beta; linarith
  have hBound : Tendsto (fun n : ℕ => (C*Rmax*Smax)*((tipCount c n:ℝ)^2/(n:ℝ)^beta)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tip_square_div_rpow_vanishes hc hb).const_mul (C*Rmax*Smax))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound ?_ ?_
  · filter_upwards [hSize] with n h
    have hDb := scale_pos h.1
    have hBase : 0 ≤ baseBudget (D n) := by unfold baseBudget; positivity
    have hp0 := h.2.2.1
    have hR0 := h.2.2.2.2.1
    have hS0 := h.2.2.2.2.2.2.1
    positivity
  · filter_upwards [hSize,eventually_ge_atTop (1:ℕ)] with n hz hn
    obtain ⟨hD0,hD,hp0,hp,hR0,hR,hS0,hS⟩ := hz
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnp : (0:ℝ) < n := by linarith
    have hX : 1 ≤ (n:ℝ)^eta := Real.one_le_rpow hn' hEta
    have hW := witness_polynomial_budget ((n:ℝ)^eta) ((n:ℝ)^((1:ℝ)/2)) (D n) (p n)
      (R n) (S n) (tipCount c n) hX hD0 hD hp0 hp hR0 hS0
    have hGeom : (((n:ℝ)^eta)^55)/((n:ℝ)^((1:ℝ)/2)) = ((n:ℝ)^beta)⁻¹ := by
      rw [←Real.rpow_mul_natCast hnp.le,←Real.rpow_sub hnp,←Real.rpow_neg hnp.le]
      congr 1
      unfold beta
      push_cast
      ring
    have hPos : 0 ≤ ((n:ℝ)^beta)⁻¹*(tipCount c n:ℝ)^2 := by positivity
    rw [hGeom] at hW
    refine hW.trans ?_
    change C*R n*S n*((n:ℝ)^beta)⁻¹*(tipCount c n:ℝ)^2 ≤ _
    have hRS := mul_le_mul hR hS hS0 hRmax
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRS (show 0 ≤ C by unfold C; positivity)) hPos
    convert hh using 1 <;> ring

theorem polynomial_pool_and_cavity_loss_vanishes
    {c beta : ℝ} (hc : 0 < c) (hb : 0 < beta)
    (D delta eps : ℕ → ℝ)
    (hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)^beta ≤ D n)
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ delta n ∧ delta n ≤ ((n:ℝ)^beta)⁻¹)
    (hE : ∀ᶠ n : ℕ in atTop, 0 ≤ eps n ∧ eps n ≤ ((n:ℝ)^beta)⁻¹) :
    Tendsto (fun n =>
      let k := (tipCount c n:ℝ)
      k*(delta n+(k-1)/D n)+k*(2*eps n+(1+2*D n)⁻¹)) atTop (𝓝 0) := by
  have hC := (tip_square_div_rpow_vanishes hc hb).const_mul (5:ℝ)
  rw [mul_zero] at hC
  have hK := (tipCount_mul_log_div_log hc).eventually (Ioi_mem_nhds hc)
  have hB :
      ∀ᶠ n : ℕ in atTop, 0 ≤ (tipCount c n:ℝ)*(delta n+((tipCount c n:ℝ)-1)/D n)+
          (tipCount c n:ℝ)*(2*eps n+(1+2*D n)⁻¹) ∧
        (tipCount c n:ℝ)*(delta n+((tipCount c n:ℝ)-1)/D n)+
          (tipCount c n:ℝ)*(2*eps n+(1+2*D n)⁻¹) ≤ 5*((tipCount c n:ℝ)^2/(n:ℝ)^beta) := by
    filter_upwards [hD,hδ,hE,hK,eventually_ge_atTop (1:ℕ)] with n hDn hδn hEn hk hn
    let K := (tipCount c n:ℝ)
    let b := (n:ℝ)^beta
    have hNP : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hBP : 0 < b := Real.rpow_pos_of_pos hNP _
    have hDP := hBP.trans_le hDn
    have hk1 : 1 ≤ K := by
      have hne : tipCount c n ≠ 0 := by
        intro he
        have hk' : (0:ℝ) < (tipCount c n:ℝ) * Real.log (tipCount c n:ℝ)/Real.log (n:ℝ) := hk
        simp [he] at hk'
      change (1:ℝ) ≤ (tipCount c n:ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have hk0 : 0 ≤ K := by linarith
    have hinvD : (D n)⁻¹ ≤ b⁻¹ := inv_le_inv₀ hDP hBP |>.2 hDn
    have hInv : (1+2*D n)⁻¹ ≤ b⁻¹ :=
      (inv_le_inv₀ (by positivity : 0 < 1+2*D n) hBP).2 (by linarith)
    have hSub : (K-1)/D n ≤ K*b⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (by linarith) hinvD (by positivity) hk0
    have hlhs0 : 0 ≤ K*(delta n+(K-1)/D n)+K*(2*eps n+(1+2*D n)⁻¹) :=
      add_nonneg (mul_nonneg hk0 (add_nonneg hδn.1 (div_nonneg (by linarith) hDP.le)))
        (mul_nonneg hk0 (by have := hEn.1; positivity))
    have hOne : b⁻¹ ≤ K*b⁻¹ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (show 0 ≤ b⁻¹ by positivity)
    refine ⟨hlhs0,?_⟩
    have hL := mul_le_mul_of_nonneg_left (add_le_add (hδn.2.trans hOne) hSub) hk0
    have hR := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hEn.2.trans hOne) (by norm_num : 0 ≤ (2:ℝ))) (hInv.trans hOne)) hk0
    exact (add_le_add hL hR).trans_eq (by change _ = 5*(K^2/b); ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
    (hB.mono (fun _ h => h.1)) (hB.mono (fun _ h => h.2))

/-- The complete aggregate relative lower error is zero in the limit
once the common-prefix failure tends to zero, pool/physical cavity
relative errors have any polynomial rate, and the scored lower
witness bound is on the strictly thin side. -/
theorem combined_lower_error_vanishes
    {c beta : ℝ} (hc : 0 < c) (hb : 0 < beta)
    (D delta eps commonBad scored : ℕ → ℝ)
    (hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)^beta ≤ D n)
    (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ delta n ∧ delta n ≤ ((n:ℝ)^beta)⁻¹)
    (hE : ∀ᶠ n : ℕ in atTop, 0 ≤ eps n ∧ eps n ≤ ((n:ℝ)^beta)⁻¹)
    (hBad : Tendsto commonBad atTop (𝓝 0)) (hScored : Tendsto scored atTop (𝓝 0)) :
    Tendsto (fun n =>
      let k := (tipCount c n:ℝ)
      k*(delta n+(k-1)/D n)+commonBad n+k*(2*eps n+(1+2*D n)⁻¹)+scored n) atTop (𝓝 0) := by
  have h := ((polynomial_pool_and_cavity_loss_vanishes hc hb D delta eps hD hδ hE).add hBad).add hScored
  simp only [zero_add] at h
  exact h.congr (fun n => by dsimp; ring)


end
end JSP960.BookSingleSurvival.ThinCutAsymptotic


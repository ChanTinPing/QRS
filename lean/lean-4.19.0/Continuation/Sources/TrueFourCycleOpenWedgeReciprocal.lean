module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleSharedPaddedCorridor
public import TrueFourCycleNativeTerminalRate
@[expose] public section

/-! Moderate and overflow prices lose at most n^(1/2) on deleting the
one fixed dummy from each spread support, at the unchanged integer cut. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline Filter
open scoped Topology
noncomputable section

theorem eventually_open_wedge_padded_reciprocal
    (δ : ℕ→ℝ) {u : ℝ} (hu : 0<u)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop,∀ cap : ℕ,(cap:ℝ)≤(n:ℝ)^(1/500:ℝ)→
      let p := paddedPrefixDensity cap (lowerCommonSteps n) n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
      0<p ∧ p≤1 ∧ p⁻¹≤(n:ℝ)^(1/2:ℝ) := by
  let ε := sharedCutEta
  have hUpper := eventual_const_rpow_absorption (c:=(44/10:ℝ))
    (a:=2*sharedCutEta-1) (b:=0) (by norm_num [sharedCutEta])
  filter_upwards [hδ,eventually_shared_c4_padded_corridor δ hu hδ,hUpper,
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)]
    with n hd hCorr hN hInt hn
  intro cap hCap p
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hε0 : 0≤ε := sharedCutEta_lower_admissible.1.le
  have hε1 : ε≤(1:ℝ)/2 := by norm_num [ε,sharedCutEta]
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges hε0 hε1 hn
  have hm' : 0<lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hm
  have hEll : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hQ : (n:ℝ)^(-1/2:ℝ)≤p := by
    have h₁ : (n:ℝ)^(-1/2:ℝ)≤(n:ℝ)^(ε-1/2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h₂ : (n:ℝ)^(ε-1/2)≤lowerCommonP n :=
      (integer_cut_polynomial_corridor hε0 hε1 hn).1
    have h0 : 0≤lowerCommonP n := ((Real.rpow_pos_of_pos hn0 _).trans_le h₂).le
    have hx := paddedSpreadExponent_nonneg cap (lowerCommonSteps n) hn0 hm' hd.1 hEll
    have he := Real.exp_le_exp.mpr hx
    rw [Real.exp_zero] at he
    have h₃ : lowerCommonP n≤p := by
      change lowerCommonP n ≤ lowerCommonP n * _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he h0
    exact h₁.trans (h₂.trans h₃)
  have hp : 0<p := (Real.rpow_pos_of_pos hn0 _).trans_le hQ
  have hp₂ : p^2≤1 := by
    have hr := (hCorr cap hCap).2.2
    have hu := hInt.2.1
    rw [Real.rpow_zero] at hN
    rw [Real.rpow_sub hn0,Real.rpow_one] at hN
    have hD : (n:ℝ)*p^2≤(44/10:ℝ)*(n:ℝ)^(2*sharedCutEta) := by linarith only [hr,hu]
    calc
      p^2≤(44/10:ℝ)*(n:ℝ)^(2*sharedCutEta)/(n:ℝ) :=
        (le_div_iff₀ hn0).mpr (by simpa only [mul_comm] using hD)
      _≤1 := by simpa only [mul_div_assoc] using hN
  refine ⟨hp,by nlinarith,?_⟩
  have hInv := inv_le_inv₀ hp (Real.rpow_pos_of_pos hn0 (-1/2:ℝ))
  have heq : (((n:ℝ)^(-1/2:ℝ))⁻¹)=(n:ℝ)^(1/2:ℝ) := by
    rw [←Real.rpow_neg hn0.le]
    congr 1
    ring
  rw [←heq]
  exact hInv.mpr hQ

end
end JSP960.TrueFourCycle

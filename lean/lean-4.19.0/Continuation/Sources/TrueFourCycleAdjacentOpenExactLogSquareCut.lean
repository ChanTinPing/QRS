module

-- Source only. The ceiling cut partitions long factorial/short relative bills exactly.
public import TrueFourCycleAdjacentOpenTrimCutoff
public import TrueFourCycleAdjacentOpenActualPowerRates
public import TrueFourCycleEffectiveSignedResourceProxyPathPolylogScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.BookJointSurvival.Timeline
open scoped Topology Classical
noncomputable section

def adjacentOpenNativeLongStart (n : ℕ) : ℕ := ⌈(Real.log (n:ℝ))^2⌉₊

/-- The short retained set retains every genuine effective length
strictly below the *same* log-square cutoff used for long discard.
The private depth remains ≥half on all those lengths. -/
theorem eventually_adjacent_open_exact_log_square_cut :
    ∀ᶠ n : ℕ in atTop,
      let M := adjacentOpenNativeLongStart n
      let D := lowerCommonD n
      let ε := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      2≤M ∧ 0≤ε ∧ ε≤1 ∧
      ∀ L : ℕ,L<M →
        (L:ℝ)≤(Real.log (n:ℝ))^2 ∧ (L:ℝ)≤(1+Real.log (n:ℝ))^2 ∧
        4*L≤nativeTerminalDepth n ∧
        (1+ε)^(Fintype.card (EffectivePathLifeKey L)-1)≤2 := by
  have hη : 0<sharedCutEta := sharedCutEta_lower_admissible.1
  have hθ : 0<nativeTerminalTheta := by norm_num [nativeTerminalTheta]
  have hK := effective_proxy_fixed_polylog_below_small_power 4 2 hθ
    (by norm_num)
  have hTrim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (adjacent_open_short_trim_log_square (c:=61481) (η:=sharedCutEta) (by norm_num) hη)
  have hE := eventual_const_rpow_absorption (c:=(61481:ℝ)) (a:= -sharedCutEta) (b:=0)
    (by linarith only [hη])
  have hLog := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop 2)
  filter_upwards [hK,hTrim,hE,hLog,eventually_adjacent_open_actual_cut_scale] with n hK hTrim hE hLog hD
  intro M D ε
  rcases hD with ⟨hN,_,hD,_,hDLo,_,_⟩
  have hN₀ : 0<(n:ℝ) := zero_lt_one.trans_le hN
  have hU : 0≤Real.log (n:ℝ) := by linarith
  have hM : 2≤M := by
    have H : (2:ℝ)≤(Real.log (n:ℝ))^2 := by nlinarith only [hLog,sq_nonneg (Real.log (n:ℝ)-2)]
    exact_mod_cast H.trans (Nat.le_ceil _)
  have hQ : (n:ℝ)^sharedCutEta≤Real.sqrt D := by
    have H := Real.sqrt_le_sqrt hDLo
    rw [Real.sqrt_eq_rpow ((n:ℝ)^(2*sharedCutEta)),←Real.rpow_mul hN₀.le,
      show (2*sharedCutEta)*(1/(2:ℝ))=sharedCutEta by ring] at H
    exact H
  have hE₀ : 0≤ε := by unfold ε; positivity
  have hE' : ε≤61481/(n:ℝ)^sharedCutEta := by
    have hR : (n:ℝ)^(-sharedCutEta/2)≤1 := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hη])
    unfold ε
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hR (by positivity)) (by norm_num)).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hN₀ _) hQ
  have hE₁ : ε≤1 := hE'.trans (by
    rw [div_eq_mul_inv,←Real.rpow_neg hN₀.le]
    simpa only [Real.rpow_zero] using hE)
  refine ⟨hM,hE₀,hE₁,?_⟩
  intro L hL
  have hLS : (L:ℝ)≤(Real.log (n:ℝ))^2 := (Nat.lt_ceil.mp hL).le
  have hSquare : (L:ℝ)≤(1+Real.log (n:ℝ))^2 := by nlinarith only [hLS,hU]
  refine ⟨hLS,hSquare,?_,hTrim L hLS ε hE₀ hE'⟩
  have hPow : (Real.log (n:ℝ))^2≤(1+20*Real.log (n:ℝ))^2 := by
    exact pow_le_pow_left₀ hU (by linarith only [hU]) _
  have H : (4:ℝ)*(L:ℝ)≤(nativeTerminalDepth n:ℝ) :=
    (mul_le_mul_of_nonneg_left (hLS.trans hPow) (by norm_num)).trans
      (hK.trans (Nat.le_ceil _))
  exact_mod_cast H

#print axioms eventually_adjacent_open_exact_log_square_cut
end
end JSP960.TrueFourCycle

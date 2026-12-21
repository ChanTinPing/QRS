module

-- Source only. Arbitrary factorial truncation before relative calibration.
public import TrueFourCycleAdjacentOpenPositiveLengthTail
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

theorem adjacent_open_finite_factorial_mass (F : Finset ℕ) {U : ℝ}
    (hU : 0≤U) {m : ℕ} (hF : ∀ L∈F,m≤L) :
    (∑ L∈F,(512*U)^L/(L.factorial:ℝ))≤Real.exp (1024*U)/(2:ℝ)^m := by
  have hExp : (∑ L∈F,(1024*U)^L/(L.factorial:ℝ))≤Real.exp (1024*U) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).sum_le_tsum F (fun L _=>by positivity)
  have hAt (L : ℕ) (hL : L∈F) :
      (512*U)^L/(L.factorial:ℝ)≤(1024*U)^L/(L.factorial:ℝ)/(2:ℝ)^m := by
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^m)).2
    calc
      _ ≤ ((512*U)^L/(L.factorial:ℝ))*(2:ℝ)^L :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hF L hL)) (by positivity)
      _ = _ := by
        rw [show (1024*U)^L=(512*U)^L*(2:ℝ)^L by rw [←mul_pow]; congr 1; ring]
        ring
  refine (sum_le_sum hAt).trans ?_
  rw [←Finset.sum_div]
  exact div_le_div_of_nonneg_right hExp (by positivity)

theorem adjacent_open_finite_factorial_total (F : Finset ℕ) {U : ℝ}
    (hU : 0≤U) :
    (∑ L∈F,(512*U)^L/(L.factorial:ℝ))≤Real.exp (512*U) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial _).sum_le_tsum F (fun L _=>by positivity)

/-- The clock horizon is the actual integer-cut horizon. Both a fixed
positive row and its polynomially many long tails are paid at the
same cutoff, without an extended common field assumption. -/
theorem eventually_adjacent_open_homogeneous_coarse_scale (b : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let U := Real.log (1+2*lowerCommonD n)/2
      let m := ⌈(Real.log (n:ℝ))^2⌉₊
      12*Real.exp (513*U)≤(n:ℝ)^(1/100:ℝ) ∧
      (n:ℝ)^2*(12*Real.exp (1025*U)/(2:ℝ)^m)≤(n:ℝ)^(-b) := by
  let C := 12*(9:ℝ)^(1025/2:ℝ)
  have hExp : 2*sharedCutEta*(1025/2)<(1/100:ℝ) := by norm_num [sharedCutEta]
  filter_upwards [eventual_const_rpow_absorption (c:=C) hExp,native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ),adjacent_open_length_tail_arbitrary_power (2+1/100) b]
    with n hAbs hNum hn hTo
  intro U m
  dsimp only at hNum
  let D := lowerCommonD n
  have hD : 0≤D := by linarith only [hNum.1]
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  have hN₀ : 0<(n:ℝ) := zero_lt_one.trans_le hN
  have hOne : 1≤(n:ℝ)^(2*sharedCutEta) :=
    Real.one_le_rpow hN (mul_nonneg (by norm_num) sharedCutEta_lower_admissible.1.le)
  have hDU : 1+2*D≤9*(n:ℝ)^(2*sharedCutEta) := by
    have hD' : D≤4*(n:ℝ)^(2*sharedCutEta) := hNum.2.1
    linarith only [hD',hOne]
  have hPos : 0<1+2*D := by positivity
  have hU : 0≤U := div_nonneg (Real.log_nonneg (by linarith only [hD])) (by norm_num)
  have hCommon : 12*Real.exp (1025*U)≤(n:ℝ)^(1/100:ℝ) := by
    change 12*Real.exp (1025*(Real.log (1+2*D)/2))≤_
    rw [show (1025:ℝ)*(Real.log (1+2*D)/2)=Real.log (1+2*D)*(1025/2) by ring,
      Real.exp_mul,Real.exp_log hPos]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hPos.le hDU (by norm_num))
      (by norm_num : (0:ℝ)≤12)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hN₀.le]
    rw [←mul_assoc]
    exact hAbs
  constructor
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hU]))
      (by norm_num : (0:ℝ)≤12)).trans hCommon
  · have hm : (Real.log (n:ℝ))^2≤(m:ℝ) := Nat.le_ceil _
    have hTo := hTo m hm
    calc
      _ ≤ (n:ℝ)^2*((n:ℝ)^(1/100:ℝ)/(2:ℝ)^m) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCommon (by positivity)) (by positivity)
      _ = Real.exp ((2+1/100)*Real.log (n:ℝ))/(2:ℝ)^m := by
        rw [←mul_div_assoc,←Real.rpow_natCast,←Real.rpow_add hN₀,Real.rpow_def_of_pos hN₀,
          mul_comm (Real.log (n:ℝ))]
        norm_num
      _ ≤ _ := hTo

#print axioms adjacent_open_finite_factorial_mass
#print axioms eventually_adjacent_open_homogeneous_coarse_scale
end
end JSP960.TrueFourCycle

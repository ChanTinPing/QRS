module

public import TrueFourCycleNativeLateGlobalSeries
public import TrueFourCycleNativeInitialCanonicalAnnealed
@[expose] public section

/-! Numeric margin for the shared integer cut. No new choice of
cutoff exponent is hidden in the factorial summation. Once the
effective chart constants are pinned, the strict inequality below
is the exact check needed to pay the entire late error. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 7000000 in
theorem eventually_native_late_chart_scalar
    (C R : ℝ) (hC : 0≤C) (hR : 1≤R) (E L : ℕ)
    (margin : sharedCutEta*(5+2*(L:ℝ)+22*C)<(1:ℝ)/4) :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
    let D := lowerCommonD n
    p^5*(2*D)^L*(R^(E+L)*((E+L).factorial:ℝ)*Real.exp 1)^3*
      Real.exp ((7/2)*Real.exp 1*C*Real.log (1+2*D))≤(n:ℝ)^(-9/4:ℝ) := by
  let η := sharedCutEta
  let T := (R^(E+L)*((E+L).factorial:ℝ)*Real.exp 1)^3
  let K := 3^5*(8:ℝ)^L*T*(9:ℝ)^(11*C)
  let rate := (-1/2+η)*5+(2*η)*(L:ℝ)+(2*η)*(11*C)
  have hη : 0≤η := sharedCutEta_lower_admissible.1.le
  have hM : rate<(-9/4:ℝ) := by
    have h : rate=(-5/2:ℝ)+η*(5+2*(L:ℝ)+22*C) := by unfold rate; ring
    rw [h]
    linarith only [margin]
  have hScale := eventual_const_rpow_absorption (c:=K) hM
  filter_upwards [hScale,native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with n hScale hNum hn
  intro p hp hDens D
  let X := (n:ℝ)
  have hX : 1≤X := by change (1:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hX0 : 0<X := by linarith
  have hD : 1≤D := hNum.1
  have hDhi : D≤4*X^(2*η) := hNum.2.1
  have hQ : 1≤X^(2*η) := Real.one_le_rpow hX (by positivity)
  have hP : p≤3*X^(-1/2+η) := by
    apply (pow_le_pow_iff_left₀ hp (show 0≤3*X^(-1/2+η) by positivity) (by decide : 2≠0)).mp
    have hp2 : p^2≤8*X^(2*η-1) := by
      rw [Real.rpow_sub hX0,Real.rpow_one,←mul_div_assoc]
      apply (le_div_iff₀ hX0).mpr
      linarith only [hDens,hDhi]
    refine hp2.trans ?_
    rw [mul_pow,←Real.rpow_mul_natCast hX0.le,
      show ((-1/2+η)*(2:ℕ):ℝ)=2*η-1 by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hSmall : (2*D)^L≤(8*X^(2*η))^L :=
    pow_le_pow_left₀ (by linarith) (by linarith only [hDhi]) _
  have hLog : 0≤Real.log (1+2*D) := Real.log_nonneg (by linarith)
  have he : Real.exp 1≤(3:ℝ) :=
    (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286:ℝ)<3)).le
  have hCprime : (7/2)*Real.exp 1*C≤11*C := by
    have h₁ := mul_le_mul_of_nonneg_right he hC
    nlinarith only [h₁,hC]
  have hLarge : Real.exp ((7/2)*Real.exp 1*C*Real.log (1+2*D))≤
      (9*X^(2*η))^(11*C) := by
    calc
      _ ≤ Real.exp (Real.log (1+2*D)*(11*C)) := Real.exp_le_exp.mpr (by
        rw [mul_comm (Real.log _)]; exact mul_le_mul_of_nonneg_right hCprime hLog)
      _ = (1+2*D)^(11*C) := (Real.rpow_def_of_pos (by linarith : 0<1+2*D) _).symm
      _ ≤ (9*X^(2*η))^(11*C) := Real.rpow_le_rpow (by linarith)
        (by linarith only [hDhi,hQ]) (by positivity)
  calc
    _ ≤ (3*X^(-1/2+η))^5*(8*X^(2*η))^L*T*(9*X^(2*η))^(11*C) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hp hP _) hSmall
        (by positivity) (by positivity)) (by positivity)) hLarge (by positivity) (by positivity)
    _ = K*X^rate := by
      unfold K rate
      rw [mul_pow,mul_pow,Real.mul_rpow (by norm_num : (0:ℝ)≤9) (by positivity),
        ←Real.rpow_mul_natCast hX0.le,←Real.rpow_mul_natCast hX0.le,←Real.rpow_mul hX0.le,
        Real.rpow_add hX0,Real.rpow_add hX0]
      push_cast
      ring
    _ ≤ _ := hScale

theorem native_shared_late_chart_has_margin
    {C : ℝ} {L : ℕ} (hC : C≤100000000) (hL : L≤100000) :
    sharedCutEta*(5+2*(L:ℝ)+22*C)<(1:ℝ)/4 := by
  have hL' : (L:ℝ)≤100000 := by exact_mod_cast hL
  norm_num [sharedCutEta]
  linarith only [hC,hL']

end
end JSP960.TrueFourCycle


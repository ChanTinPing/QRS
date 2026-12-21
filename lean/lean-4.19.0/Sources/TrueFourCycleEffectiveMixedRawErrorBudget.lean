module

public import TrueFourCycleEffectiveMixedNeutralUnitBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateInitialAtZero
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped Topology
noncomputable section

theorem effective_mixed_native_denominator_safe {h U : ℝ} (hh : 1≤h)
    (hU : 0≤U) (hUS : U≤degreeGateNormHorizon h) :
    0<h*Real.exp (-U) ∧ (h*Real.exp (-U))⁻¹ ≤ 3 := by
  have hD : 0<h*Real.exp (-U) := mul_pos (zero_lt_one.trans_le hh) (Real.exp_pos _)
  have hf : (h*Real.exp (-U))⁻¹=Real.exp U/h := by
    rw [mul_inv,←Real.exp_neg,neg_neg,div_eq_mul_inv,mul_comm]
  have hX : 2*degreeGateNormHorizon h=Real.log (1+2*h) := by unfold degreeGateNormHorizon; ring
  have hE : Real.exp U≤3*h := by
    calc
      _ ≤ Real.exp (2*degreeGateNormHorizon h) := Real.exp_monotone (by linarith)
      _ = 1+2*h := by rw [hX,Real.exp_log (by linarith)]
      _ ≤ _ := by linarith
  exact ⟨hD,by rw [hf]; exact (div_le_iff₀ (zero_lt_one.trans_le hh)).mpr hE⟩

theorem effective_native_raw_mixed_polynomial_error_budget :
    ∀ᶠ N : ℕ in atTop, 3*(N:ℝ)^(3/4:ℝ)≤(N:ℝ)/lowerCommonD N := by
  have hA := eventual_const_rpow_absorption (c:=12) (a:=(3/4:ℝ)+2*sharedCutEta) (b:=1)
    (by norm_num [sharedCutEta])
  filter_upwards [hA,
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)] with N hN hD h12
  have hP : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hq : 0<lowerCommonD N := zero_lt_one.trans_le hD.1
  apply (le_div_iff₀ hq).mpr
  calc
    _ ≤ 3*(N:ℝ)^(3/4:ℝ)*(4*(N:ℝ)^(2*sharedCutEta)) :=
      mul_le_mul_of_nonneg_left hD.2.1 (by positivity)
    _ = 12*(N:ℝ)^((3/4:ℝ)+2*sharedCutEta) := by rw [Real.rpow_add hP]; ring
    _ ≤ _ := by simpa only [Real.rpow_one] using hN

#print axioms effective_native_raw_mixed_polynomial_error_budget
end
end JSP960.TrueFourCycle


module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

/-- A whole-roster n⁻⁴ leftover may be charged to a single fixed
slot at its Q/D² scale, without dividing by the triangle count. -/
theorem effective_proxy_local_retained_tail_absorb :
    ∀ᶠ n : ℕ in atTop,∀ V∈Icc 0 (degreeGateNormHorizon (lowerCommonD n)),
      let D := lowerCommonD n
      3*(n:ℝ)^(-4:ℝ)≤3*Real.exp (-V)/D^2 ∧
      3*(n:ℝ)^(-4:ℝ)≤3/D^2 := by
  filter_upwards [effective_proxy_mixed_actual_phase_scale,native_terminal_integer_bounds,
    eventually_ge_atTop (3:ℕ)] with n hScale hNum hn
  intro V hV D
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  have hD : 0<D := zero_lt_one.trans_le hNum.1
  have hRaw : (n:ℝ)^(1/8000:ℝ)≤n := by
    conv_rhs => rw [←Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hD' : D≤n := by linarith only [hNum.2.2.2.2.2.2.2.2.2,hRaw]
  have hPow : (n:ℝ)^(-4:ℝ)*(n:ℝ)^2=(n:ℝ)^(-2:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hn0]
    norm_num
  have hQ : (n:ℝ)^(-2:ℝ)≤Real.exp (-V) := by
    refine (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (-2:ℝ)≤-1)).trans ?_
    simpa only [Real.rpow_neg hn0.le,Real.rpow_one] using (hScale V hV).2
  have hAct : 3*(n:ℝ)^(-4:ℝ)≤3*Real.exp (-V)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    calc
      _ ≤ (3*(n:ℝ)^(-4:ℝ))*(n:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hD' 2) (by positivity)
      _ = 3*(n:ℝ)^(-2:ℝ) := by rw [mul_assoc,hPow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by norm_num)
  refine ⟨hAct,hAct.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV.1)) (by norm_num : (0:ℝ)≤3)

#print axioms effective_proxy_local_retained_tail_absorb
end
end JSP960.TrueFourCycle

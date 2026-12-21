module

public import TrueFourCycleEffectiveSignedResourceProxyPathPolylogScale
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedRetainedSize
public import TrueFourCycleEffectiveSignedResourceProxyPhaseChart
public import TrueFourCycleEffectivePhysicalAnchorNumerics
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

/-- Uniform crude phase polynomial for the mixed absolute source.
At no point is an absolute sum of path words substituted for the
separate signed equal-time row. -/
theorem effective_proxy_mixed_word_scale {N D U V c : ℝ}
    (hN : 1≤N) (hD : 1≤D) (hc : 0≤c)
    (hU : U∈Icc (0:ℝ) (Real.log N)) (hV : V∈Icc (0:ℝ) (Real.log N))
    (L : ℕ) (hL : (L:ℝ)+1≤c*(1+Real.log N)^2) :
    (((L+1:ℕ):ℝ)*(2*(U+V+U*V))+(L:ℝ)*(2*min U V)+4*D⁻¹) ≤
      (4*c+4)*(1+Real.log N)^4 := by
  let x := 1+Real.log N
  have hX : 1≤x := by unfold x; linarith [Real.log_nonneg hN]
  have hp : (L:ℝ)+1≤c*x^2 := hL
  have hp' : (L:ℝ)≤c*x^2 := by linarith
  have hZ : 0≤2*(U+V+U*V) := by have := hU.1;have := hV.1;positivity
  have hM : 0≤2*min U V := by have := le_min hU.1 hV.1;positivity
  have huv : U*V≤(Real.log N)^2 := by
    rw [pow_two]
    exact mul_le_mul hU.2 hV.2 hV.1 (Real.log_nonneg hN)
  have hUB : 2*(U+V+U*V)≤2*x^2 := by unfold x;nlinarith only [hU.2,hV.2,huv]
  have hVB : 2*min U V≤2*x^2 := by
    have h := (min_le_left U V).trans hU.2
    have hlog := Real.log_nonneg hN
    unfold x
    nlinarith only [h,hlog,sq_nonneg (Real.log N)]
  have hh := one_le_pow₀ (n:=4) hX
  have hi : D⁻¹≤1 := inv_le_one_of_one_le₀ hD
  rw [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (c*x^2)*(2*x^2)+(c*x^2)*(2*x^2)+4 := by
      exact add_le_add (add_le_add
        (mul_le_mul hp hUB hZ (by positivity))
        (mul_le_mul hp' hVB hM (by positivity))) (by linarith)
    _ ≤ (4*c+4)*x^4 := by nlinarith only [hh]

/-- Every physical horizon is between 0 and log n at the actual
integer cut, and the weakest common survival scale is at least
1/n. This is used only to absorb the already negligible discarded
cone contribution, not to weaken the retained passive Q factor. -/
theorem effective_proxy_mixed_actual_phase_scale :
    ∀ᶠ n : ℕ in atTop,∀ u∈Icc (0:ℝ) (degreeGateNormHorizon (lowerCommonD n)),
      u≤Real.log (n:ℝ) ∧ (n:ℝ)⁻¹≤Real.exp (-u) := by
  filter_upwards [native_terminal_integer_bounds,eventually_ge_atTop (3:ℕ)] with n hn hN
  intro u hu
  have hN' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hNP : (0:ℝ)<n := zero_lt_one.trans_le hN'
  have hD : 0<lowerCommonD n := zero_lt_one.trans_le hn.1
  have hCut := hn.2.2.2.2.2.2.2.2.2
  have hRaw : (n:ℝ)^(1/8000:ℝ)≤n := by
    conv_rhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
  have hD' : lowerCommonD n≤n := by linarith only [hCut,hRaw]
  have hLog := hu.2.trans (effective_anchor_horizon_log (by exact_mod_cast hN) hD hD')
  refine ⟨hLog,?_⟩
  rw [←Real.exp_log hNP,←Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg hLog)

#print axioms effective_proxy_mixed_word_scale
#print axioms effective_proxy_mixed_actual_phase_scale
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatCentralBudget
public import TrueFourCycleEffectiveSignedResourceProxyPathRepeatBoundaryScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory intervalIntegral
open scoped Classical Interval
noncomputable section

/-- With a fixed short word, retain the central exp(min) precisely.
Pulling out U^p V^q (rather than summing the full positive series)
keeps one exponential of endpoint survival after actual restoration. -/
theorem effective_proxy_fixed_short_spoke_phase (p q : ℕ)
    {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    effectiveProxyRepeatSpokePhaseCost p q U V ≤
      U*V*(Real.exp (min U V)*effectiveFactorialLengthWeight U V (p,q)) := by
  let F := fun x y => Real.exp (min x y) *
    effectiveFactorialLengthWeight (U-x) (V-y) (p,q)
  let C := Real.exp (min U V)*effectiveFactorialLengthWeight U V (p,q)
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry effectiveFactorialLengthWeight
    fun_prop
  have hA : Continuous (fun x => ∫ y in (0:ℝ)..V,F x y) :=
    continuous_parametric_intervalIntegral_of_continuous (μ:=volume)
      (a₀:=0) hF (s:=fun _=>V) continuous_const
  have hPt (x y : ℝ) (hx : x∈Icc (0:ℝ) U) (hy : y∈Icc (0:ℝ) V) : F x y≤C := by
    unfold F C effectiveFactorialLengthWeight
    have hX := sub_nonneg.mpr hx.2
    have hY := sub_nonneg.mpr hy.2
    have hPX := pow_le_pow_left₀ hX (sub_le_self U hx.1) p
    have hPY := pow_le_pow_left₀ hY (sub_le_self V hy.1) q
    have he := Real.exp_le_exp.mpr (min_le_min hx.2 hy.2)
    gcongr
  unfold effectiveProxyRepeatSpokePhaseCost
  change (∫ x in (0:ℝ)..U,∫ y in (0:ℝ)..V,F x y) ≤ _
  calc
    _ ≤ ∫ x in (0:ℝ)..U,V*C :=
      integral_mono_on hU (hA.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (by
        intro x hx
        have hX : Continuous (F x) := by
          unfold F effectiveFactorialLengthWeight
          fun_prop
        calc
          _ ≤ ∫ y in (0:ℝ)..V,C := integral_mono_on hV (hX.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) (fun y hy=>hPt x y hx hy)
          _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul])
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_assoc U V]

theorem effective_proxy_fixed_short_face_phase (p q : ℕ)
    {U V : ℝ} (hU : 0≤U) (hV : 0≤V) :
    effectiveProxyRepeatFacePhaseCost p q U V ≤
      min U V*(Real.exp (min U V)*effectiveFactorialLengthWeight U V (p,q)) := by
  let F := fun x=>Real.exp x * effectiveFactorialLengthWeight (U-x) (V-x) (p,q)
  let C := Real.exp (min U V)*effectiveFactorialLengthWeight U V (p,q)
  have hF : Continuous F := by unfold F effectiveFactorialLengthWeight; fun_prop
  unfold effectiveProxyRepeatFacePhaseCost
  change (∫ x in (0:ℝ)..min U V,F x) ≤ _
  calc
    _ ≤ ∫ x in (0:ℝ)..min U V,C :=
      integral_mono_on (le_min hU hV) (hF.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (by
          intro x hx
          unfold F C effectiveFactorialLengthWeight
          have hX := sub_nonneg.mpr (hx.2.trans (min_le_left U V))
          have hY := sub_nonneg.mpr (hx.2.trans (min_le_right U V))
          have hPX := pow_le_pow_left₀ hX (sub_le_self U hx.1) p
          have hPY := pow_le_pow_left₀ hY (sub_le_self V hx.1) q
          have he := Real.exp_le_exp.mpr hx.2
          gcongr)
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

#print axioms effective_proxy_fixed_short_spoke_phase
#print axioms effective_proxy_fixed_short_face_phase
end
end JSP960.TrueFourCycle

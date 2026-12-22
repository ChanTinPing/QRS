module

-- Unverified source: exact changing-limit integrals as a continuous fixed-domain field.
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FunProp
@[expose] public section

/-! The two-horizon raw error need not be defined by its ordered formula
off the time triangle. One may extend it by the same raw connected
three-read expression on the square. This module then handles the
moving integral without imposing continuity across a discontinuous
ordered-region indicator and without a boundedness parameter. -/
namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

def rawProxyUnitClip (t : ℝ) : ℝ := max 0 (min t 1)

theorem raw_proxy_unit_clip_mem (t : ℝ) : rawProxyUnitClip t∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem raw_proxy_unit_clip_eq {t : ℝ} (h : t∈Icc (0:ℝ) 1) : rawProxyUnitClip t=t := by
  unfold rawProxyUnitClip
  rw [min_eq_left h.2,max_eq_right h.1]

theorem raw_proxy_unit_clip_continuous : Continuous rawProxyUnitClip := by
  unfold rawProxyUnitClip
  fun_prop

def rawProxyMovingIntegral (F : ℝ×ℝ→ℝ) (t : ℝ) : ℝ :=
  rawProxyUnitClip t * ∫ u in Icc (0:ℝ) 1,F (rawProxyUnitClip t,rawProxyUnitClip (rawProxyUnitClip t*u))

theorem raw_proxy_moving_integral_continuous (F : ℝ×ℝ→ℝ)
    (hF : ContinuousOn F ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1))) :
    Continuous (rawProxyMovingIntegral F) := by
  let G (t u : ℝ) := F (rawProxyUnitClip t,rawProxyUnitClip (rawProxyUnitClip t*u))
  have hC := raw_proxy_unit_clip_continuous
  have hMap : Continuous (fun z : ℝ×ℝ=>(rawProxyUnitClip z.1,
      rawProxyUnitClip (rawProxyUnitClip z.1*z.2))) := by fun_prop
  have hG : Continuous (Function.uncurry G) := hF.comp_continuous hMap
    (fun z=>⟨raw_proxy_unit_clip_mem z.1,raw_proxy_unit_clip_mem _⟩)
  exact hC.mul (continuous_parametric_integral_of_continuous hG isCompact_Icc)

theorem raw_proxy_moving_integral_eq (F : ℝ×ℝ→ℝ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    rawProxyMovingIntegral F t=∫ s in (0:ℝ)..t,F (t,s) := by
  unfold rawProxyMovingIntegral
  rw [raw_proxy_unit_clip_eq ht]
  have hEq : (∫ u in Icc (0:ℝ) 1,F (t,rawProxyUnitClip (t*u))) =
      ∫ u in Icc (0:ℝ) 1,F (t,t*u) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have hz : t*u∈Icc (0:ℝ) 1 := ⟨mul_nonneg ht.1 hu.1,by
      have h := mul_le_mul ht.2 hu.2 hu.1 zero_le_one
      simpa only [one_mul] using h⟩
    change F (t,rawProxyUnitClip (t*u)) = F (t,t*u)
    rw [raw_proxy_unit_clip_eq hz]
  rw [hEq,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
  simpa only [smul_eq_mul,mul_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (fun s=>F (t,s)) t)

#print axioms raw_proxy_moving_integral_continuous
#print axioms raw_proxy_moving_integral_eq
end
end JSP960.TrueFourCycle

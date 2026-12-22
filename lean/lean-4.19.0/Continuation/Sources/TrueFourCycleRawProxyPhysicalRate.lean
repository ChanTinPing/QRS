module

-- Unverified source: growth multiplier on the exact accepted integer cutoff.
public import TrueFourCycleRawProxyCumulativeClose
public import TrueFourCycleRawProxyMovingIntegral
public import TrueFourCycleNativeSourcePhysicalBudget
@[expose] public section

/-! Nat cutoff and D come from the existing actual-prefix guard.
This growth control is physical-time, not a spectral approximation. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval
noncomputable section

def rawProxyPhysicalProfile (D t : ℝ) : ℝ :=
  (Real.sqrt (1+2*D*rawProxyUnitClip t))⁻¹

def rawProxyPhysicalPhase (D : ℝ) : ℝ := Real.log (1+2*D)/2

theorem raw_proxy_physical_profile_continuous {D : ℝ} (hD : 0≤D) :
    Continuous (rawProxyPhysicalProfile D) := by
  unfold rawProxyPhysicalProfile
  have hc := raw_proxy_unit_clip_continuous
  apply Continuous.inv₀ (by fun_prop)
  intro t
  have ht := (raw_proxy_unit_clip_mem t).1
  have hp : 0<1+2*D*rawProxyUnitClip t := by
    nlinarith only [mul_nonneg hD ht]
  exact Real.sqrt_ne_zero'.mpr hp

theorem raw_proxy_physical_profile_unit {D : ℝ} (hD : 0≤D) (t : ℝ) :
    rawProxyPhysicalProfile D t∈Icc (0:ℝ) 1 := by
  have ht := (raw_proxy_unit_clip_mem t).1
  have h := Real.sqrt_le_sqrt (show 1≤1+2*D*rawProxyUnitClip t by
    nlinarith only [mul_nonneg hD ht])
  rw [Real.sqrt_one] at h
  exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _),
    inv_le_one_of_one_le₀ h⟩

theorem raw_proxy_physical_profile_square {D t : ℝ} (hD : 0≤D) (ht : t∈Icc (0:ℝ) 1) :
    (rawProxyPhysicalProfile D t)^2=(1+2*D*t)⁻¹ := by
  have h : 0≤1+2*D*t := by nlinarith only [mul_nonneg hD ht.1]
  unfold rawProxyPhysicalProfile
  rw [raw_proxy_unit_clip_eq ht,inv_pow,Real.sq_sqrt h]

theorem raw_proxy_physical_profile_integral {D u : ℝ} (hD : 0≤D) (hu : u∈Icc (0:ℝ) 1) :
    D*rawProxyPrimitive (fun t=>rawProxyPhysicalProfile D t^2) u = Real.log (1+2*D*u)/2 := by
  have hC := raw_proxy_physical_profile_continuous hD
  let A (t : ℝ) := Real.log (1+2*D*t)/2
  have hA (t : ℝ) (ht : t∈Icc (0:ℝ) u) : 0<1+2*D*t := by
    nlinarith only [mul_nonneg hD ht.1]
  have hLin (t : ℝ) : HasDerivAt (fun s=>1+2*D*s) (2*D) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2*D)).const_add 1
  have hDiff (t : ℝ) (ht : t∈Icc (0:ℝ) u) : HasDerivAt A (D*rawProxyPhysicalProfile D t^2) t := by
    have d := (((Real.hasDerivAt_log (hA t ht).ne').comp t (hLin t)).div_const 2)
    rw [raw_proxy_physical_profile_square hD ⟨ht.1,ht.2.trans hu.2⟩]
    have hFactor : D*(1+2*D*t)⁻¹=(1+2*D*t)⁻¹*(2*D)/2 := by ring
    rw [hFactor]
    exact d
  have hJ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
    (show ContinuousOn A (Icc (0:ℝ) u) from fun t ht=>(hDiff t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hDiff t (Ioo_subset_Icc_self ht))
    ((continuous_const.mul (hC.pow 2)).intervalIntegrable 0 u)
  rw [intervalIntegral.integral_const_mul] at hJ
  simpa only [rawProxyPrimitive,A,mul_zero,add_zero,Real.log_one,zero_div,sub_zero] using hJ

theorem raw_proxy_physical_phase_budget {D : ℝ} (hD : 0<D) :
    rawProxyPhysicalPhase D/D∈Icc (0:ℝ) 1 := by
  have hU : 1≤1+2*D := by linarith
  have h0 : 0<1+2*D := zero_lt_one.trans_le hU
  have hp := Real.log_le_sub_one_of_pos h0
  constructor
  · exact div_nonneg (div_nonneg (Real.log_nonneg hU) (by norm_num)) hD.le
  · exact (div_le_one hD).mpr (by unfold rawProxyPhysicalPhase; linarith only [hp])

theorem eventually_raw_proxy_actual_growth_factor :
    ∀ᶠ n : ℕ in atTop,
      let D := lowerCommonD n
      (180072:ℝ)*Real.exp (2000000*(D*rawProxyPrimitive (fun t=>rawProxyPhysicalProfile D t^2) 1+1))≤
        (n:ℝ)^(1/1000:ℝ) := by
  let A := 180072*Real.exp 2000000*(9:ℝ)^(1000000:ℝ)
  have hExpo : 2*sharedCutEta*(1000000:ℝ)<(1/1000:ℝ) := by norm_num [sharedCutEta]
  filter_upwards [eventual_const_rpow_absorption (c:=A) hExpo,native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hAbs hNums hn
  intro D
  dsimp only at hNums
  have hD : 0≤D := by linarith only [hNums.1]
  have hX : 1≤(n:ℝ) := by exact_mod_cast hn
  have hM : 1≤(n:ℝ)^(2*sharedCutEta) :=
    Real.one_le_rpow hX (mul_nonneg (by norm_num) sharedCutEta_lower_admissible.1.le)
  have hSize : 1+2*D≤9*(n:ℝ)^(2*sharedCutEta) := by
    have hDupper : D≤4*(n:ℝ)^(2*sharedCutEta) := hNums.2.1
    linarith only [hDupper,hM]
  have hT : 0<1+2*D := by linarith only [hD]
  rw [raw_proxy_physical_profile_integral hD ⟨zero_le_one,le_rfl⟩,mul_one]
  have hScalar :
      Real.exp (2000000*(Real.log (1+2*D)/2+1)) =
        Real.exp 2000000*(1+2*D)^(1000000:ℝ) := by
    rw [show (2000000:ℝ)*(Real.log (1+2*D)/2+1) =
      2000000+Real.log (1+2*D)*1000000 by ring,
      Real.exp_add,Real.exp_mul,Real.exp_log hT]
  rw [hScalar]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hT.le hSize (by norm_num)) (Real.exp_nonneg _)) (by norm_num)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul (by positivity)]
  convert hAbs using 1
  unfold A
  ring

#print axioms eventually_raw_proxy_actual_growth_factor
end
end JSP960.TrueFourCycle

module

public import CriticalQueryActualLateNativeScalarTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

theorem native_sqrt_power_upper {R x a : ℝ} (hR : 0<R) (hx : 0≤x) (h : x≤R^a) :
    Real.sqrt x≤R^(a/2) := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.rpow_nonneg hR.le _)).mp
  rw [Real.sq_sqrt hx,←Real.rpow_mul_natCast hR.le]
  convert h using 2
  push_cast
  ring

set_option maxHeartbeats 1200000 in
/-- Deterministic arithmetic for the true/reference clipped count
calendar. Root cost uses the finite critical-window mismatch δ. -/
theorem native_calendar_width_root_power
    (R K C δ p ℓ M T a η : ℝ)
    (hR : 2≤R) (ha : (3/4:ℝ)≤a) (haU : a≤1) (hη : 0≤η)
    (hK0 : 0<K) (hC0 : 0≤C) (hδ0 : 0≤δ) (hp0 : 0≤p)
    (hℓ0 : 0≤ℓ) (hM0 : 0≤M) (hT0 : 0≤T)
    (hK : K≤R^a) (hC : C+1≤R^η) (hδ : δ≤R^(-1/3+η))
    (hp : p≤2/R) (hℓ : ℓ≤R^η) (hM : M≤1+2*R*δ) (hT : T≤R^(-3:ℝ)) :
    let Y := intervalThreshold (C+1) 1 K ℓ
    let Q := 1+2*Y+M*δ+K*T
    let J := 1+Y+K*(δ+K*(C+1)*p+T)
    0≤Q ∧ Q≤13*R^(a/2+2*η) ∧ 0≤J ∧ J≤9*R^(2*a-1+2*η) := by
  dsimp only
  let Y := intervalThreshold (C+1) 1 K ℓ
  let Q := 1+2*Y+M*δ+K*T
  let J := 1+Y+K*(δ+K*(C+1)*p+T)
  let qpow := a/2+2*η
  let jpow := 2*a-1+2*η
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have h0 (e : ℝ) : 0≤R^e := Real.rpow_nonneg hR0.le _
  have mono {a b : ℝ} (hab : a≤b) : R^a≤R^b := Real.rpow_le_rpow_of_exponent_le hR1 hab
  have hOneQ : 1≤R^qpow := Real.one_le_rpow hR1 (by unfold qpow; linarith)
  have hOneJ : 1≤R^jpow := Real.one_le_rpow hR1 (by unfold jpow; linarith)
  have hY0 : 0≤Y := by unfold Y intervalThreshold; positivity
  have hY : Y≤4*R^qpow := by
    unfold Y
    rw [native_interval_threshold_eq (C+1) K ℓ hK0 hℓ0]
    have h0' := native_sqrt_power_upper hR0 (mul_nonneg hℓ0 hK0.le)
      (latePhysicalPowerMul R ℓ K η a hR0 hℓ0 hK0.le hℓ hK)
    have hh := latePhysicalPowerMul R (C+1) (Real.sqrt (ℓ*K)) η ((η+a)/2) hR0
      (by positivity) (Real.sqrt_nonneg _) hC h0'
    have hh' := hh.trans (mono (show η+(η+a)/2≤qpow by unfold qpow; linarith))
    have hmul := mul_le_mul_of_nonneg_left hh' (show 0≤(4:ℝ) by norm_num)
    nlinarith only [hmul]
  have hYJ : Y≤4*R^jpow := hY.trans (mul_le_mul_of_nonneg_left
    (mono (by unfold qpow jpow; linarith)) (by norm_num))
  have hMδ : M*δ≤3*R^qpow := by
    have hδq : δ≤R^qpow := hδ.trans (mono (show -1/3+η≤qpow by unfold qpow; linarith))
    have hs := latePhysicalPowerSquare R δ (-1/3+η) hR0 hδ0 hδ
    have hd : R*δ^2≤R^qpow := by
      nth_rw 1 [←Real.rpow_one R]
      exact (latePhysicalPowerMul R _ _ 1 (2*(-1/3+η)) hR0
        (by positivity) (sq_nonneg _) le_rfl hs).trans (mono (show 1+2*(-1/3+η)≤qpow by unfold qpow; linarith))
    have hProd := mul_le_mul_of_nonneg_right hM hδ0
    nlinarith only [hProd,hδq,hd]
  have hKTq : K*T≤R^qpow := by
    exact (latePhysicalPowerMul R K T a (-3) hR0 hK0.le hT0 hK hT).trans
      (mono (show a-3≤qpow by unfold qpow; linarith))
  have hKTj : K*T≤R^jpow := by
    exact (latePhysicalPowerMul R K T a (-3) hR0 hK0.le hT0 hK hT).trans
      (mono (by unfold jpow; linarith))
  have hKδ : K*δ≤R^jpow := by
    exact (latePhysicalPowerMul R K δ a (-1/3+η) hR0 hK0.le hδ0 hK hδ).trans
      (mono (by unfold jpow; linarith))
  have hKCp : K*(K*(C+1)*p)≤2*R^jpow := by
    have hkc := latePhysicalPowerMul R (K^2) (C+1) (2*a) η hR0 (sq_nonneg _) (by positivity)
      (latePhysicalPowerSquare R K a hR0 hK0.le hK) hC
    have h := mul_le_mul hkc hp hp0 (h0 _)
    have he : R^(2*a+η)*(2/R)=2*R^(2*a-1+η) := by
      rw [show 2*a-1+η=(2*a+η)-1 by ring,Real.rpow_sub hR0,Real.rpow_one]
      ring
    rw [he] at h
    have hv := h.trans (mul_le_mul_of_nonneg_left (mono (show 2*a-1+η≤jpow by unfold jpow; linarith)) (by norm_num))
    nlinarith only [hv]
  change 0≤Q ∧ Q≤13*R^qpow ∧ 0≤J ∧ J≤9*R^jpow
  refine ⟨by unfold Q; positivity,?_,by unfold J; positivity,?_⟩
  · unfold Q
    linarith only [hOneQ,hY,hMδ,hKTq]
  · unfold J
    nlinarith only [hOneJ,hYJ,hKδ,hKTj,hKCp]

#print axioms native_calendar_width_root_power
end
end JSP960.CriticalQuery.FixedSample

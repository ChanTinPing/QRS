module

public import TrueFourCycleEffectiveSignedResourceProxyPathWeightedArmTime
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped BigOperators Interval Classical
noncomputable section

/-- The *majorant* is changed to the phase coordinate; the literal
topology cutoff need only be interval-integrable before comparison.
This prevents a continuity premise from excluding the hard short
path and shared-mark boundaries. -/
theorem effective_proxy_phase_integral_majorant
    {D b : ℝ} (hD : 0<D) (hb : 0≤b) (_ht : effectiveLinkPhysicalTime D b≤1)
    (F G : ℝ→ℝ) (hFI : IntervalIntegrable F volume 0 (effectiveLinkPhysicalTime D b))
    (hG : Continuous G)
    (h : ∀ u∈Icc (0:ℝ) b,|F (effectiveLinkPhysicalTime D u)| * (Real.exp (2*u)/D)≤G u) :
    |∫ t in (0:ℝ)..effectiveLinkPhysicalTime D b,F t|≤∫ u in (0:ℝ)..b,G u := by
  let φ := effectiveLinkPhysicalTime D
  let u := fun t=>Real.log (1+2*D*max 0 t)/2
  have hφ : StrictMono φ := by
    intro x y hxy
    unfold φ effectiveLinkPhysicalTime
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1)
      (by positivity)
  have hφ0 : φ 0=0 := by simp [φ,effectiveLinkPhysicalTime]
  have ht0 : 0≤φ b := hφ0 ▸ hφ.monotone hb
  have hU (t : ℝ) (ht' : t∈Icc (0:ℝ) (φ b)) : φ (u t)=t := by
    have ht0' := ht'.1
    have hLog : 0 < 1+2*D*t := by positivity
    unfold φ effectiveLinkPhysicalTime u
    rw [max_eq_right ht0', show 2*(Real.log (1+2*D*t)/2) = Real.log (1+2*D*t) by ring,
      Real.exp_log hLog]
    field_simp [hD.ne']
    ring
  have huC : Continuous u := by
    unfold u
    have hP : Continuous (fun t : ℝ=>1+2*D*max 0 t) := by fun_prop
    refine (hP.log (fun t=>?_)).div_const (2:ℝ)
    have H : 0 ≤ max (0:ℝ) t := le_max_left _ _
    positivity
  let K := fun t=>D*Real.exp (-2*u t)*G (u t)
  have hKC : Continuous K :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul huC))).mul (hG.comp huC)
  have hPos (t : ℝ) : 0<Real.exp (2*u t)/D := by positivity
  have hRecip (t : ℝ) : D*Real.exp (-2*u t)=(Real.exp (2*u t)/D)⁻¹ := by
    rw [show -2*u t=-(2*u t) by ring,Real.exp_neg,inv_div]
    ring
  calc
    _ ≤ ∫ t in (0:ℝ)..φ b,|F t| := intervalIntegral.abs_integral_le_integral_abs ht0
    _ ≤ ∫ t in (0:ℝ)..φ b,K t := by
      apply intervalIntegral.integral_mono_on ht0 hFI.abs (hKC.intervalIntegrable _ _)
      intro t ht'
      have he := hU t ht'
      have htL : φ 0≤φ (u t) := by rw [hφ0,he]; exact ht'.1
      have htR : φ (u t)≤φ b := he.le.trans ht'.2
      have H := h (u t) ⟨hφ.le_iff_le.mp htL,hφ.le_iff_le.mp htR⟩
      change |F (φ (u t))| * (Real.exp (2*u t)/D)≤G (u t) at H
      rw [he] at H
      unfold K
      rw [hRecip,mul_comm,←div_eq_mul_inv]
      exact (le_div_iff₀ (hPos t)).mpr H
    _ = _ := by
      have H := intervalIntegral.integral_comp_mul_deriv
        (f:=φ) (f':=fun v=>Real.exp (2*v)/D) (a:=0) (b:=b) (g:=K)
        (fun v _=>effective_link_physical_time_deriv D v hD) (by fun_prop) hKC
      rw [hφ0] at H
      rw [←H]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb] at hx
      have hL : 0≤φ x := hφ0 ▸ hφ.monotone hx.1
      have he : u (φ x)=x := hφ.injective (hU (φ x) ⟨hL,hφ.monotone hx.2⟩)
      change (D*Real.exp (-2*u (φ x))*G (u (φ x)))*(Real.exp (2*x)/D)=G x
      rw [hRecip,he]
      calc
        _ = G x*(Real.exp (2*x)/D)⁻¹*(Real.exp (2*x)/D) := by ring
        _ = _ := inv_mul_cancel_right₀ (by positivity) _

#print axioms effective_proxy_phase_integral_majorant
end
end JSP960.TrueFourCycle

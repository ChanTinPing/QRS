module

public import TrueFourCycleIndependentOffShortActualReleasePriceFactor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive
noncomputable section

/-- Use the fixed exponents of the true gradient, the all-dial
relative price and both remaining boundary prices, before summing
over original accepted steps. -/
theorem off_short_release_fixed_step_price
    (N m h q C W R Cw Cr Ce : ℝ) (hN : 1≤N) (hm : 0< m) (hh : 0<h)
    (hThin : N^(2*offDeepEta)≤h)
    (hq : 0≤q) (hq' : q≤(Real.sqrt h)⁻¹)
    (hC : 0≤C) (hW : 0≤W) (hR : 0≤R) (hCw : 0≤Cw) (hCr : 0≤Cr) (hCe : 0≤Ce)
    (hWidth : W/(N*h)≤Cw*N^(offDeepEta/20))
    (hPaid : R≤N^offShortReleaseV+
      Ce*N^(4*offShortReleaseV+offFreshShortSigma)*Real.sqrt h+
      Cr*N^(offDeepEta/20)) :
    (2*(C*Real.sqrt N*N^offShortReleaseGradientExponent/Real.sqrt h)/(m*h/6))*
      (q*W*R)/N^(3/2:ℝ)≤
      (3/m)*((4*C*Cw*(1+Ce+Cr))*N^(-offShortReleaseGamma)) := by
  have hN0 : 0<N := by linarith
  let ω := offShortReleaseGradientExponent
  let κ := offDeepEta
  let σ := offFreshShortSigma
  let v := offShortReleaseV
  have hκ : 0≤κ := by unfold κ; norm_num [offDeepEta]
  have hRoot : N^κ≤Real.sqrt h := by
    rw [Real.sqrt_eq_rpow]
    have hPow : (N^(2*κ))^(1/2:ℝ)=N^κ := by
      rw [←Real.rpow_mul hN0.le]
      congr 1
      ring
    rw [←hPow]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hThin (by norm_num)
  have h₁ : N^v/h≤N^(v-2*κ) := by
    rw [Real.rpow_sub hN0]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN0.le _) (Real.rpow_pos_of_pos hN0 _) hThin
  have h₂ : (Ce*N^(4*v+σ)*Real.sqrt h)/h≤Ce*N^(4*v+σ-κ) := by
    rw [Real.rpow_sub hN0]
    have hS := Real.sqrt_pos.2 hh
    have hEq : Real.sqrt h/h=(Real.sqrt h)⁻¹ := by
      apply (div_eq_iff hh.ne').mpr
      field_simp [hS.ne']
      exact Real.sq_sqrt hh.le
    rw [mul_div_assoc,hEq,div_eq_mul_inv,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hN0 κ) hRoot)
      (mul_nonneg hCe (Real.rpow_nonneg hN0.le _))
  have h₃ : (Cr*N^(κ/20))/h≤Cr*N^(κ/20-2*κ) := by
    rw [Real.rpow_sub hN0,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hN0.le _) (Real.rpow_pos_of_pos hN0 _) hThin) hCr
  have hRR : R/h≤N^(v-2*κ)+Ce*N^(4*v+σ-κ)+Cr*N^(κ/20-2*κ) := by
    have ht := div_le_div_of_nonneg_right hPaid hh.le
    rw [add_div,add_div] at ht
    exact ht.trans (add_le_add (add_le_add h₁ h₂) h₃)
  obtain ⟨hE₁,hE₂,hE₃,_⟩ := off_short_release_exact_gradient_rate_margins
  have hr₁ : ω+κ/20+(v-2*κ)≤ -offShortReleaseGamma := by linarith
  have hr₂ : ω+κ/20+(4*v+σ-κ)≤ -offShortReleaseGamma := by linarith
  have hr₃ : ω+κ/20+(κ/20-2*κ)≤ -offShortReleaseGamma := by linarith
  refine (off_short_release_step_factor N m h q C W R ω hN0 hm hh hq hq' hC hW hR).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (4*C*N^ω*(Cw*N^(κ/20)))*
        (N^(v-2*κ)+Ce*N^(4*v+σ-κ)+Cr*N^(κ/20-2*κ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hWidth (by positivity)) hRR
      · positivity
      · positivity
    _ = (4*C*Cw)*(N^(ω+κ/20+(v-2*κ))+Ce*N^(ω+κ/20+(4*v+σ-κ))+
          Cr*N^(ω+κ/20+(κ/20-2*κ))) := by
      simp only [Real.rpow_add hN0]
      ring
    _ ≤ (4*C*Cw)*(N^(-offShortReleaseGamma)+Ce*N^(-offShortReleaseGamma)+
          Cr*N^(-offShortReleaseGamma)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add (Real.rpow_le_rpow_of_exponent_le hN hr₁)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hr₂) hCe))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hr₃) hCr)
    _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

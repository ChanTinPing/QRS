module

public import TrueFourCycleLongInjectiveFiniteDepth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real JSP960.TrueFourCycle JSP960.BookPrivateCavity
noncomputable section

/-- The actual finite-depth all-dial bound uses a quadratic term in
the recipient defect. Its feasibility inequality pays that quadratic
before the extra X^2 in the cavity remainder is inserted. -/
theorem longInjective_actual_clock_parameter_upper
    (h S δ X : ℝ) (hh : 0<h) (hS : 0≤S) (hδ : 0≤δ) (hX : 1≤X) (hSX : S≤X)
    (hhδ : 1/h≤δ) (hSmall : 3200*X^2*(1000*X^3*δ)≤1) :
    let r := 1000*X^3*δ
    let ρ := 8*S/h
    let η := degreeGateCavityError h S r δ 2 X
    0≤η ∧ η≤500*X^3*δ ∧ ρ≤8*X*δ ∧ η≤1 := by
  intro r ρ η
  have hX0 : 0≤X := zero_le_one.trans hX
  have hρ : ρ≤8*X*δ := by
    calc
      ρ = 8*S*(1/h) := by unfold ρ; ring
      _ ≤ 8*X*δ := by gcongr
  have hR : r^2≤(5/16:ℝ)*X*δ := by
    have HP := mul_le_mul_of_nonneg_right hSmall (show 0 ≤ r by unfold r; positivity)
    have HE : 3200*X^2*(1000*X^3*δ)*r=3200*X^2*r^2 := by unfold r; ring
    rw [HE,one_mul] at HP
    apply le_of_mul_le_mul_left ?_ (show 0<3200*X^2 by positivity)
    exact HP.trans_eq (by unfold r; ring)
  have hI : δ+2*(3*(8*S/h)+400*r^2)+96/h≤395*X*δ := by
    have hδX : δ≤X*δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hδ
    have hM := mul_le_mul_of_nonneg_left hhδ (show (0:ℝ)≤96 by norm_num)
    rw [mul_one_div] at hM
    change 8*S/h≤8*X*δ at hρ
    nlinarith only [hδX,hM,hR,hρ]
  have hη : η≤500*X^3*δ := by
    unfold η degreeGateCavityError
    calc
      _ ≤ X*X*(395*X*δ)+8*X*δ := by gcongr
      _ ≤ _ := by
        have H : X*δ≤X^3*δ := by
          apply mul_le_mul_of_nonneg_right _ hδ
          calc
            X = X^1 := by rw [pow_one]
            _ ≤ X^3 := pow_le_pow_right₀ hX (by norm_num)
        nlinarith only [H,show 0≤X^3*δ by positivity]
  have hX2 : (1:ℝ)≤X^2 := one_le_pow₀ hX
  have hD : 500*X^3*δ≤1 := by
    have H := mul_le_mul_of_nonneg_right hX2 (show 0≤1000*X^3*δ by positivity)
    nlinarith only [hSmall,H,show 0≤X^3*δ by positivity]
  exact ⟨by unfold η degreeGateCavityError; positivity,hη,hρ,hη.trans hD⟩

theorem longInjective_actual_clock_band_price
    (h S δ X : ℝ) (hh : 0<h) (hS : 0≤S) (hδ : 0≤δ) (hX : 1≤X) (hSX : S≤X)
    (hhδ : 1/h≤δ) (hSmall : 3200*X^2*(1000*X^3*δ)≤1) :
    let ρ := 8*S/h
    let η := degreeGateCavityError h S (1000*X^3*δ) δ 2 X
    (1+6*ρ)*Real.exp η-1+δ≤1200*X^3*δ ∧ ρ+δ≤9*X*δ := by
  intro ρ η
  obtain ⟨hη0,hη,hρ,hη1⟩ := longInjective_actual_clock_parameter_upper
    h S δ X hh hS hδ hX hSX hhδ hSmall
  change 0 ≤ η at hη0
  have hE := Real.abs_exp_sub_one_le (show |η|≤1 by rw [abs_of_nonneg hη0]; exact hη1)
  have hL : Real.exp η-1≤2*η := (le_abs_self _).trans (by simpa only [abs_of_nonneg hη0] using hE)
  have hU : Real.exp η≤3 := by linarith only [hη1,hL]
  have hρ0 : 0≤ρ := by unfold ρ; positivity
  have hH := mul_le_mul_of_nonneg_left hU (show 0≤6*ρ by positivity)
  have hδX : δ≤X*δ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hδ
  have hδXX : X*δ≤X^3*δ :=
    mul_le_mul_of_nonneg_right (by
      calc
        X = X^1 := by rw [pow_one]
        _ ≤ X^3 := pow_le_pow_right₀ hX (by norm_num)) hδ
  exact ⟨by nlinarith only [hL,hH,hη,hρ,hδX,hδXX],
    by linarith only [hρ,hδX]⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

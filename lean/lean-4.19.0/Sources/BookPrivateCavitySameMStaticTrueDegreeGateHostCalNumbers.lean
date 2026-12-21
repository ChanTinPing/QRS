module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualCal
public import BookPrivateCavityBannedAsymptotic
public import BookPrivateCavitySpectralAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set NormedSpace Asymptotics Real
open JSP960.BookJointSurvival
open scoped Classical BigOperators ENNReal Topology
noncomputable section

theorem degree_gate_actual_cal_numbers {a : ℝ} (ha : 0<a) :
    ∀ᶠ x : ℝ in atTop,∀ h : ℝ,
      x^a≤h → h≤x →
      let P := x^(a/16)
      let δ := x^(-a)
      let r := x^(-a/4)
      let S := degreeGateNormHorizon h
      let ρ := 8*S/h
      0<h ∧ 0<r ∧ r≤1/4 ∧ 0≤δ ∧ 0≤P ∧
      degreeGateCavityError h S r δ 2 P < r ∧ 3*ρ≤1/2 ∧
      (1+6*ρ)*Real.exp (degreeGateCavityError h S r δ 2 P)+r ≤ 1+20*r := by
  have hScalar := eventually_banned_scalar_stability ha
  have hLog := (isLittleO_log_rpow_atTop (show 0<a/16 by linarith)).bound (show (0:ℝ)<1 by norm_num)
  have hPow := (tendsto_rpow_atTop (show 0<a/4 by linarith)).eventually_ge_atTop 96
  filter_upwards [hScalar,hLog,hPow,eventually_ge_atTop (3:ℝ)] with x hB hLog hPow hx
  intro h hLo hHi P δ r S ρ
  have hx0 : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hh : 0<h := (Real.rpow_pos_of_pos hx0 _).trans_le hLo
  have hr0 : 0<r := Real.rpow_pos_of_pos hx0 _
  have hrq : r≤1/96 := by
    change x^(-a/4) ≤ _
    rw [show -a/4= -(a/4) by ring,Real.rpow_neg hx0.le,inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPow
  have hδ : 0≤δ := Real.rpow_nonneg hx0.le _
  have hP : 0≤P := Real.rpow_nonneg hx0.le _
  have hS0 : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hS : S≤P := by
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg hP,one_mul] at hLog
    exact (normalizedFinalTime_le_log hx hh hHi).trans hLog
  obtain ⟨hd0,hdHalf,hQ0,hQ,hE⟩ := hB h S P δ 96 hLo hS0 hS hP le_rfl hδ le_rfl
    (by norm_num) hPow
  let Q := P*Real.exp (P*S*(2*96/h))
  have hQP : P≤Q := by
    dsimp [Q]
    calc
      P = P*1 := (mul_one P).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) hP
  have hErr : degreeGateCavityError h S r δ 2 P<r := by
    apply lt_of_le_of_lt _ hE
    unfold degreeGateCavityError
    have hNon : 0≤δ+2*(3*(8*S/h)+400*r^2)+96/h := by positivity
    have hE' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQP hS0) hNon
    have hEq : δ+2*(3*(8*S/h)+400*r^2)+96/h =
        δ+96/h+2*(3*(8*S/h)+400*r^2) := by ring
    rw [hEq] at hE'
    rw [hEq]
    exact add_le_add_right hE' _
  have hρ0 : 0≤ρ := by dsimp [ρ]; positivity
  have hρ : ρ≤r := by
    unfold degreeGateCavityError at hErr
    have H : 0≤P*S*(δ+2*(3*(8*S/h)+400*r^2)+96/h) := by positivity
    exact le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_left H) hErr)
  have hExp : Real.exp r≤1+2*r := by
    refine (Real.exp_bound_div_one_sub_of_interval hr0.le (by linarith)).trans ?_
    apply (div_le_iff₀ (show 0<1-r by linarith)).mpr
    nlinarith [mul_nonneg hr0.le (show 0≤1-2*r by linarith)]
  refine ⟨hh,hr0,by linarith,hδ,hP,hErr,by linarith,?_⟩
  have he : Real.exp (degreeGateCavityError h S r δ 2 P) ≤ 1+2*r :=
    (Real.exp_le_exp.mpr hErr.le).trans hExp
  have H := mul_le_mul (by linarith only [hρ] : 1+6*ρ≤1+6*r) he (Real.exp_nonneg _) (by positivity)
  nlinarith [mul_nonneg hr0.le (show 0≤1- r by linarith)]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

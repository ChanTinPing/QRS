module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCalNumbers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set NormedSpace Real Asymptotics
open JSP960.BookJointSurvival
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGateRowRounded (x a h : ℝ) : ℕ := ⌈(1+x^(-a))*h⌉₊

theorem degree_gate_actual_temporal_numbers {a : ℝ} (ha : 0<a) :
    ∀ᶠ x : ℝ in atTop,∀ h : ℝ,
      x^a≤h → h≤x →
      let L := degreeGateRowRounded x a h
      let H := 1+20*x^(-a/4)
      let ζ := H^2-1
      let η := (L:ℝ)/h-1
      (1+x^(-a))*h≤L ∧ h≤L ∧ (L:ℝ)≤2*h ∧
      0≤H ∧ H≤2 ∧ 0≤ζ ∧ 0≤η ∧ H^2=1+ζ ∧ (L:ℝ)=h*(1+η) ∧
      degreeGateNormHorizon h*(ζ+η+ζ*η)≤1 := by
  have hLog := (isLittleO_log_rpow_atTop (show 0<a/16 by linarith)).bound (show (0:ℝ)<1 by norm_num)
  have hPow := (tendsto_rpow_atTop (show 0<a/4 by linarith)).eventually_ge_atTop 100
  have hPow' := (tendsto_rpow_atTop (show 0<3*a/16 by linarith)).eventually_ge_atTop 98
  filter_upwards [hLog,hPow,hPow',eventually_ge_atTop (3:ℝ)] with x hLog hPow hPow' hx
  intro h hLo hHi L H ζ η
  have hx0 : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hh : 0<h := (Real.rpow_pos_of_pos hx0 _).trans_le hLo
  let r := x^(-a/4)
  let δ := x^(-a)
  have hr0 : 0<r := Real.rpow_pos_of_pos hx0 _
  have hδ0 : 0≤δ := Real.rpow_nonneg hx0.le _
  have hδr : δ≤r := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hr1 : r≤1/100 := by
    change x^(-a/4) ≤ _
    rw [show -a/4= -(a/4) by ring,Real.rpow_neg hx0.le,inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPow
  have hL : (1+δ)*h≤(L:ℝ) := Nat.le_ceil _
  have hLh : h≤(L:ℝ) := (by nlinarith [mul_nonneg hδ0 hh.le] : h ≤ (1+δ)*h).trans hL
  have hLT : (L:ℝ) < (1+δ)*h+1 := by
    apply Nat.ceil_lt_add_one
    positivity
  have hInv : h⁻¹≤δ := by
    dsimp [δ]
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hLo
  have hη : 0≤η := sub_nonneg.mpr ((le_div_iff₀ hh).mpr (by simpa using hLh))
  have hηr : η≤2*r := by
    have hQ := (div_lt_div_iff_of_pos_right hh).mpr hLT
    rw [add_div,mul_div_cancel_right₀ _ hh.ne',one_div] at hQ
    change (L:ℝ)/h-1≤2*r
    linarith
  have hH : H=1+20*r := rfl
  have hHz : 0≤H := by rw [hH]; positivity
  have hH2 : H≤2 := by rw [hH]; linarith
  have hζ0 : 0≤ζ := by dsimp [ζ]; rw [hH]; nlinarith
  have hζr : ζ≤44*r := by
    have hr2 := mul_le_mul_of_nonneg_left hr1 hr0.le
    dsimp [ζ]
    rw [hH]
    nlinarith
  have hLId : (L:ℝ)=h*(1+η) := by unfold η; field_simp; ring
  have hL2 : (L:ℝ)≤2*h := by
    rw [hLId]
    have H : 1+η≤2 := by linarith only [hηr,hr1]
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left H hh.le)
  have hZ : ζ+η+ζ*η≤98*r := by
    have hU := mul_le_mul hζr hηr hη (by positivity)
    have hR := mul_le_mul_of_nonneg_left hr1 hr0.le
    nlinarith only [hζr,hηr,hU,hR]
  have hS0 : 0≤degreeGateNormHorizon h := (degree_gate_normal_horizon_pos h hh).le
  have hLLog : Real.log x≤x^(a/16) := by
    rwa [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),one_mul] at hLog
  have hS : degreeGateNormHorizon h≤x^(a/16) := (normalizedFinalTime_le_log hx hh hHi).trans hLLog
  refine ⟨hL,hLh,hL2,hHz,hH2,hζ0,hη,by dsimp [ζ]; ring,hLId,?_⟩
  refine (mul_le_mul hS hZ (by positivity) (Real.rpow_nonneg hx0.le _)).trans ?_
  unfold r
  rw [show x^(a/16)*(98*x^(-a/4))=98*(x^(a/16)*x^(-a/4)) by ring,
    ←Real.rpow_add hx0,show a/16+ -a/4= -(3*a/16) by ring,
    Real.rpow_neg hx0.le,←div_eq_mul_inv]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr (by simpa using hPow')

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

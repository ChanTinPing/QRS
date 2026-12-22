module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkClockEnvelope
public import TrueFourCycleLongInjectiveActualWindowCommonRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Real
open scoped Classical BigOperators Topology
noncomputable section

theorem off_long_root_signed_partial_exp_tail (J : ℕ) (x : ℝ) :
    |Real.exp x-(∑ j∈range J,x^j/(j.factorial:ℝ))|≤
      ((2:ℝ)^J)⁻¹*Real.exp (2*|x|) := by
  have hSum : HasSum (fun j : ℕ => x^j/(j.factorial:ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hT := hSum.tendsto_sum_nat
  have hLim := (hT.sub_const (∑ j∈range J,x^j/(j.factorial:ℝ))).abs
  apply le_of_tendsto hLim
  filter_upwards [eventually_ge_atTop J] with M hM
  exact off_native_root_signed_clock_finite_tail J M hM x

theorem off_long_root_signed_short_poly_bound (L : ℕ) (S : ℝ) (hS : 0≤S) :
    |offNativeSignedShortArmPoly L S|≤((L+1:ℕ):ℝ)*(1+S)^L := by
  unfold offNativeSignedShortArmPoly
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a∈range (L+1),(1+S)^L := by
      apply sum_le_sum
      intro a ha
      unfold offNativeSignedArm
      rw [abs_div,abs_pow,abs_neg,abs_of_nonneg hS,Nat.abs_cast]
      have hF : 1≤(a.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos a
      have hPow : S^a≤(1+S)^L := (pow_le_pow_left₀ hS (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by have := mem_range.mp ha; omega))
      exact (div_le_self (pow_nonneg hS _) hF).trans hPow
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]

theorem off_long_root_signed_clock_poly_bill
    (N L : ℕ) (S : ℝ) (hS : 0≤S) (hLog : S≤Real.log (N:ℝ)) :
    let J := longInjectiveMiddleLogCut N 10
    |(∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ))-
        (offNativeSignedShortArmPoly L S)^2|≤2+((L+1:ℕ):ℝ)^2*(1+S)^(2*L) := by
  intro J
  have hLogN : 0≤Real.log (N:ℝ) := hS.trans hLog
  have hL2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hCeil : ((36*Real.exp 2+10)/Real.log 2)*Real.log (N:ℝ)≤(J:ℝ) :=
    Nat.le_ceil _
  have hJ : 4*S≤((J+1:ℕ):ℝ)*Real.log 2 := by
    have H := mul_le_mul_of_nonneg_right hCeil hL2.le
    rw [show ((36*Real.exp 2+10)/Real.log 2)*Real.log (N:ℝ)*Real.log 2=
      (36*Real.exp 2+10)*Real.log (N:ℝ) by field_simp [hL2.ne'] ] at H
    have hL := mul_le_mul_of_nonneg_right (show (4:ℝ)≤36*Real.exp 2+10 by linarith [Real.exp_pos (2:ℝ)]) hLogN
    push_cast
    nlinarith only [H,hL,hLog,hL2]
  have hTail := off_long_root_signed_partial_exp_tail (J+1) (-2*S)
  have hTail' : ((2:ℝ)^(J+1))⁻¹*Real.exp (2 * |(-2*S)|)≤1 := by
    rw [abs_of_nonpos (by linarith),show 2*(-(-2*S))=4*S by ring]
    have H := Real.exp_le_exp.mpr hJ
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at H
    calc
      _ ≤ ((2:ℝ)^(J+1))⁻¹*((2:ℝ)^(J+1)) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := inv_mul_cancel₀ (by positivity)
  have hExp : |Real.exp (-2*S)|≤1 := by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hPartial : |∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ)|≤2 := by
    let A := ∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ)
    have H := abs_add_le (A-Real.exp (-2*S)) (Real.exp (-2*S))
    rw [sub_add_cancel,abs_sub_comm] at H
    exact H.trans (by linarith only [hTail.trans hTail',hExp])
  have hShort := off_long_root_signed_short_poly_bound L S hS
  have ht : |(offNativeSignedShortArmPoly L S)^2|≤((L+1:ℕ):ℝ)^2*(1+S)^(2*L) := by
    rw [abs_pow]
    calc
      _ ≤ (((L+1:ℕ):ℝ)*(1+S)^L)^2 := pow_le_pow_left₀ (abs_nonneg _) hShort _
      _ = _ := by rw [mul_pow,←pow_mul]; congr 2; omega
  have H := abs_add_le (∑ j∈range (J+1),(-2*S)^j/(j.factorial:ℝ)) (-(offNativeSignedShortArmPoly L S)^2)
  rw [abs_neg] at H
  exact H.trans (add_le_add hPartial ht)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

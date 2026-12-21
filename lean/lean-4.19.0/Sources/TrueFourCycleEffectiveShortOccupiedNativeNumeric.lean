module

public import TrueFourCycleEffectiveShortOccupiedNativeMean
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter Asymptotics
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1000000 in
theorem effective_short_prefix_spread_numeric (cap : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ∀ᶠ x : ℝ in atTop,∀ m₀ m : ℝ,
      x/4 ≤ m → m ≤ m₀ → m₀ ≤ x^2 →
      spreadLoss cap (x^b) (x^(-a)) ≤ 1 ∧
      Real.exp ((cap:ℝ)*(spreadLoss cap (x^b) (x^(-a))*(Real.log m₀-Real.log m)+3/m)) ≤ 2 := by
  have ha₀ := (tendsto_rpow_neg_atTop ha).const_mul (2:ℝ)
  have hb₀ := (tendsto_rpow_neg_atTop hb).const_mul ((cap:ℝ)/2)
  have hLoss : Tendsto (fun x : ℝ=>spreadLoss cap (x^b) (x^(-a))) atTop (𝓝 0) := by
    have h := ha₀.add hb₀
    simp only [mul_zero,zero_add] at h
    refine h.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun x hx=>?_))
    unfold spreadLoss
    simp_rw [Real.rpow_neg hx]
    ring
  have H₁ := ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero).const_mul (4:ℝ)
  have H₂ := ((isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero).const_mul (cap:ℝ)
  have H₃ : Tendsto (fun x : ℝ=>12/x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (show Tendsto (fun x : ℝ=>x⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).const_mul (12:ℝ)
  have hTop := ((H₁.add H₂).add H₃).const_mul (cap:ℝ)
  simp only [mul_zero,zero_add] at hTop
  filter_upwards [eventually_ge_atTop (4:ℝ),hLoss (Iic_mem_nhds (by norm_num : (0:ℝ)<1)),
    hTop (Iic_mem_nhds (Real.log_pos (by norm_num : (1:ℝ)<2)))] with x hx hL hT m₀ m hm hm₀ hUp
  have hx0 : 0 < x := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hmP : 0 < m := by linarith
  have h₀ : 0 < m₀ := hmP.trans_le hm₀
  have hLog : Real.log m₀-Real.log m ≤ 2*Real.log x := by
    have hL₁ := Real.log_le_log h₀ hUp
    rw [←Real.rpow_natCast,Real.log_rpow hx0] at hL₁
    push_cast at hL₁
    linarith [Real.log_nonneg hm1]
  have hLoss0 : 0 ≤ spreadLoss cap (x^b) (x^(-a)) := by unfold spreadLoss; positivity
  have hRec : 3/m ≤ 12/x := by
    calc
      _  ≤  3/(x/4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hm
      _ = _ := by ring
  have hEq : spreadLoss cap (x^b) (x^(-a))*(2*Real.log x) =
      4*(Real.log x/x^a)+(cap:ℝ)*(Real.log x/x^b) := by
    unfold spreadLoss
    simp_rw [Real.rpow_neg hx0.le]
    ring
  refine ⟨hL,?_⟩
  have hExp : (cap:ℝ)*(spreadLoss cap (x^b) (x^(-a))*(Real.log m₀-Real.log m)+3/m) ≤ Real.log 2 := by
    have hH := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hLog hLoss0) hRec) (Nat.cast_nonneg cap : (0:ℝ) ≤ cap)
    rw [hEq] at hH
    exact hH.trans hT
  exact (Real.exp_le_exp.mpr hExp).trans_eq (Real.exp_log (by norm_num))

#print axioms effective_short_prefix_spread_numeric
end
end JSP960.TrueFourCycle


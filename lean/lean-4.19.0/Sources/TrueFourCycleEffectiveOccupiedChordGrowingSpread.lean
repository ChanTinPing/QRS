module

public import TrueFourCycleEffectiveOccupiedChordWheel
public import TrueFourCycleEffectiveShortOccupiedNativeNumeric
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset Filter Asymptotics
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.SpreadFromGuard
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

theorem effective_log_nat_pow_div_real_pow (d : ℕ) {β : ℝ} (hβ : 0<β) :
    Tendsto (fun x : ℝ=>Real.log x^d/x^β) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using (isLittleO_log_rpow_rpow_atTop (d:ℝ) hβ).tendsto_div_nhds_zero

set_option maxHeartbeats 1300000 in
theorem effective_log_squared_prefix_spread_numeric {A a b : ℝ}
    (hA : 0 ≤ A) (ha : 0<a) (hb : 0<b) :
    ∀ᶠ x : ℝ in atTop,∀ (cap : ℕ) (m₀ m : ℝ),
      (cap:ℝ) ≤ A*(Real.log x)^2 → x/4 ≤ m → m ≤ m₀ → m₀ ≤ x^2 →
      spreadLoss cap (x^b) (x^(-a)) ≤ 1 ∧
      Real.exp ((cap:ℝ)*(spreadLoss cap (x^b) (x^(-a))*(Real.log m₀-Real.log m)+3/m)) ≤ 2 := by
  let e := fun x : ℝ=>2*x^(-a)+(A/2)*(Real.log x^2/x^b)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using ((tendsto_rpow_neg_atTop ha).const_mul (2:ℝ)).add
      ((effective_log_nat_pow_div_real_pow 2 hb).const_mul (A/2))
  let H := fun x : ℝ => (A*Real.log x^2)*(e x*(2*Real.log x)+12/x)
  have HT₁ := (effective_log_nat_pow_div_real_pow 3 ha).const_mul (4*A)
  have HT₂ := (effective_log_nat_pow_div_real_pow 5 hb).const_mul (A^2)
  have HT₃ := (effective_log_nat_pow_div_real_pow 2 (by norm_num : (0:ℝ)<1)).const_mul (12*A)
  have hT : Tendsto H atTop (𝓝 0) := by
    have h := (HT₁.add HT₂).add HT₃
    simp only [mul_zero,add_zero] at h
    refine h.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun x hx=>?_))
    unfold H e
    rw [Real.rpow_neg hx,Real.rpow_one]
    ring
  filter_upwards [eventually_ge_atTop (4:ℝ),he (Iic_mem_nhds (by norm_num : (0:ℝ)<1)),
    hT (Iic_mem_nhds (Real.log_pos (by norm_num : (1:ℝ)<2)))] with x hx hE hH cap m₀ m hCap hm hm₀ hUp
  have hx0 : 0<x := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hmP : 0 < m := by linarith
  have h₀ : 0 < m₀ := hmP.trans_le hm₀
  have hL : 0 ≤ Real.log m₀-Real.log m := sub_nonneg.mpr (Real.log_le_log hmP hm₀)
  have hLog : Real.log m₀-Real.log m ≤ 2*Real.log x := by
    have hL' := Real.log_le_log h₀ hUp
    rw [←Real.rpow_natCast,Real.log_rpow hx0] at hL'
    push_cast at hL'
    linarith [Real.log_nonneg hm1]
  have hLoss : spreadLoss cap (x^b) (x^(-a)) ≤ e x := by
    unfold spreadLoss e
    have h := div_le_div_of_nonneg_right hCap (show 0 ≤ 2*x^b by positivity)
    refine add_le_add_right (h.trans_eq ?_) _
    ring
  have hRec : 3/m ≤ 12/x := by
    calc
      _ ≤ 3/(x/4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hm
      _ = _ := by ring
  refine ⟨hLoss.trans hE,?_⟩
  have hel : 0 ≤ e x := by unfold e; positivity
  have h1 : spreadLoss cap (x^b) (x^(-a))*(Real.log m₀-Real.log m)+3/m ≤ e x*(2*Real.log x)+12/x :=
    add_le_add (mul_le_mul hLoss hLog hL hel) hRec
  have h2 : (cap:ℝ)*(spreadLoss cap (x^b) (x^(-a))*(Real.log m₀-Real.log m)+3/m) ≤ H x := by
    apply (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg cap)).trans
    unfold H
    refine mul_le_mul_of_nonneg_right hCap (add_nonneg (mul_nonneg hel ?_) (by positivity))
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  exact (Real.exp_le_exp.mpr (h2.trans hH)).trans_eq (Real.exp_log (by norm_num))

#print axioms effective_log_squared_prefix_spread_numeric
end
end JSP960.TrueFourCycle


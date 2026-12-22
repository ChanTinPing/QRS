module

public import TerminalDegreeMarkedSeries
@[expose] public section

/-! Absolute first-extra budget, after the mark endpoints have been
determined as the actual two tips. No polynomial cost for an arbitrary
position in a depth-dependent code is required. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
noncomputable section

theorem degree_three_path_factorial_sum
    (S T U : Finset ℕ) {D H A : ℝ} (hD : 0<D) (hH : 0≤H) (hH' : H≤2*D) (hA : 0≤A)
    (f : ℕ→ℕ→ℕ→ℝ)
    (hf : ∀ a∈S,∀ b∈T,∀ c∈U,f a b c≤A*(scale D)^3*
      coeff (4*H*timeBudget D) a * coeff (4*H*timeBudget D) b * coeff (4*H*timeBudget D) c) :
    (∑ a∈S,∑ b∈T,∑ c∈U,f a b c)≤A*(scale D)^15 := by
  have hT := JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD
  let x := 4*H*timeBudget D
  have hx : 0≤x := by positivity
  have hx' : x≤4*Real.log (scale D) := by
    calc
      _≤(8*D)*timeBudget D := mul_le_mul_of_nonneg_right (by linarith) hT
      _=_ := by unfold timeBudget scale; field_simp; ring
  have hExp : Real.exp (3*x)≤(scale D)^12 := by
    refine (Real.exp_le_exp.mpr (by linarith : 3*x≤12*Real.log (scale D))).trans_eq ?_
    rw [show (12:ℝ)=((12:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,Real.exp_log (scale_pos hD.le)]
  have hSum := three_chain_sum_le_exp S T U hx 0
  simp only [pow_zero,one_mul] at hSum
  have hFac : 0≤A*(scale D)^3 := mul_nonneg hA (pow_nonneg (scale_pos hD.le).le _)
  calc
    _≤∑ a∈S,∑ b∈T,∑ c∈U,A*(scale D)^3*coeff x a*coeff x b*coeff x c := by
      exact sum_le_sum fun a ha=>sum_le_sum fun b hb=>sum_le_sum fun c hc=>hf a ha b hb c hc
    _=A*(scale D)^3*(∑ a∈S,∑ b∈T,∑ c∈U,coeff x a*coeff x b*coeff x c) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      ring
    _≤A*(scale D)^3*Real.exp (3*x) := mul_le_mul_of_nonneg_left hSum hFac
    _≤A*(scale D)^3*(scale D)^12 := mul_le_mul_of_nonneg_left hExp hFac
    _=_ := by ring

#print axioms degree_three_path_factorial_sum
end
end JSP960.TerminalDegreeAdaptive

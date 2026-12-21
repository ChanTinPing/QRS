module

public import TrueFourCycleLogTimeDrift
public import TrueFourCycleVolterraAbsorption
@[expose] public section

/-! Normalize the true marked error once, before taking its
probability bound. In the entire physical horizon the factor
exp(2U)/(d*m_e) loses only O(sqrt d); it is not a conditional
likelihood on a rare host motif. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

theorem true_gate_logTime_factor_bound
    {d c m u : ℝ} (hd : 1 ≤ d) (hc : 0 < c)
    (hu : u ≤ normalizedFinalTime d) (hm : c*Real.exp (-u) ≤ m) :
    0 ≤ Real.exp (2*u)/(d*m) ∧
      Real.exp (2*u)/(d*m) ≤ (3/c)*Real.sqrt (3*d) := by
  have hd₀ : 0 < d := by linarith
  have hm₀ : 0 < m := (mul_pos hc (Real.exp_pos _)).trans_le hm
  have hE : Real.exp (2*normalizedFinalTime d) = 1+2*d := by
    unfold normalizedFinalTime
    rw [show 2*(Real.log (1+2*d)/2) = Real.log (1+2*d) by ring,Real.exp_log (by positivity)]
  have h2 : Real.exp (2*u) ≤ 3*d := calc
    _ ≤ Real.exp (2*normalizedFinalTime d) := Real.exp_le_exp.mpr (by linarith)
    _ = 1+2*d := hE
    _ ≤ _ := by linarith
  have h1 : Real.exp u ≤ Real.sqrt (3*d) := by
    by_contra! h
    have hQ := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity : 0 ≤ 3*d),pow_two,← Real.exp_add,
      show u+u = 2*u by ring] at hQ
    exact (not_lt_of_ge h2) hQ
  have hInv : 1/m ≤ Real.exp u/c := by
    apply (div_le_div_iff₀ hm₀ hc).mpr
    have hh := mul_le_mul_of_nonneg_right hm (Real.exp_pos u).le
    rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at hh
    simpa only [one_mul,mul_comm m] using hh
  constructor
  · positivity
  · calc
      _ = (Real.exp (2*u)/d)*(1/m) := by ring
      _ ≤ (3:ℝ)*(Real.exp u/c) := by
        apply mul_le_mul _ hInv (by positivity) (by norm_num)
        exact (div_le_iff₀ hd₀).mpr h2
      _ ≤ 3*(Real.sqrt (3*d)/c) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hc.le) (by norm_num)
      _ = _ := by ring

theorem true_normalized_marked_output_sum_le
    {I A : Type*} [Fintype I] [Fintype A]
    {d c u : ℝ} (hd : 1 ≤ d) (hc : 0 < c)
    (hu : u ≤ normalizedFinalTime d) (m : I → ℝ)
    (hm : ∀ i, c*Real.exp (-u) ≤ m i)
    (res : I → A → ℝ) (cost : I → A → ℝ)
    (hCost : ∀ i a, |res i a| ≤ cost i a) :
    (∑ i, |(∑ a, res i a) * (Real.exp (2*u)/(d*m i))|) ≤
      ((3/c)*Real.sqrt (3*d))*(∑ i,∑ a, cost i a) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hn,hf⟩ := true_gate_logTime_factor_bound hd hc hu (hm i)
  rw [abs_mul,abs_of_nonneg hn,mul_comm]
  apply mul_le_mul hf
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ => hCost i a))
  · exact abs_nonneg _
  · positivity

end
end JSP960.TrueFourCycle

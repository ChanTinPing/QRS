module

public import TrueFourCycleNormalizedRemainder
@[expose] public section

/-! The terminal contribution of the real marginal error once its
audited source inequalities are available. The terminal profile
factor exp(-S) exactly removes the exp(S) of the normalized
Volterra estimate. This is a scalar test, not a graph TV claim. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem terminal_marginal_weighted_test_from_forcing
    {I : Type*} [Fintype I] {S P b A c W : ℝ}
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hb : 0 ≤ b) (hSmall : P^2*b < 1)
    (hc : 0 ≤ c) (hW : 0 ≤ W)
    (z : ℝ → I → ℝ) (Y : ℝ → ℝ) (m r grad : I → ℝ)
    (hX : Continuous (fun u => ∑ i, |z u i|))
    (hM0 : ∀ i, 0 ≤ m i) (hM : ∀ i, m i ≤ c*Real.exp (-S))
    (hR : ∀ i, r i-m i = m i*z S i) (hGrad : ∀ i, |grad i| ≤ W)
    (hMain : ∀ u ∈ Icc 0 S,
      (∑ i, |z u i|) ≤ P * (A * Real.exp u + Y u))
    (hAux : ∀ u ∈ Icc 0 S,
      Y u ≤ P * (A * Real.exp u + b * ∫ v in (0:ℝ)..u, (u-v)*(∑ i, |z v i|))) :
    |∑ i, grad i*(r i-m i)| ≤ c*W*((P+P^2)*A/(1-P^2*b)) := by
  have hEndpoint := weighted_volterra_absorption hS hP hb hSmall hX
    (fun u _ => Finset.sum_nonneg fun i _ => abs_nonneg _) hMain hAux S ⟨hS,le_rfl⟩
  calc
    _ ≤ ∑ i, |grad i*(r i-m i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (W*(c*Real.exp (-S)))*|z S i| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hR i,abs_mul (grad i),abs_mul (m i),abs_of_nonneg (hM0 i),← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hGrad i) (hM i) (hM0 i) hW) (abs_nonneg _)
    _ = (W*(c*Real.exp (-S)))*(∑ i, |z S i|) := by rw [Finset.mul_sum]
    _ ≤ (W*(c*Real.exp (-S)))*(((P+P^2)*A/(1-P^2*b))*Real.exp S) :=
      mul_le_mul_of_nonneg_left hEndpoint (by positivity)
    _ = _ := by
      have h := Real.exp_add (-S) S
      rw [neg_add_cancel,Real.exp_zero] at h
      calc
        _ = (c*W*((P+P^2)*A/(1-P^2*b)))*(Real.exp (-S)*Real.exp S) := by ring
        _ = _ := by rw [← h,mul_one]

end
end JSP960.TrueFourCycle

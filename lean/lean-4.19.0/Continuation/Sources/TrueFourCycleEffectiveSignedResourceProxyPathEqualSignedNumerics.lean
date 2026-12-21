module

public import TrueFourCycleEffectiveSignedPrefixSpokeTop
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset
open scoped BigOperators
noncomputable section

/-- Preserve the fixed head as a polynomial, rather than paying an
additional exp(U). This is why the signed occupied source can have
a single exponential on equal phases. -/
theorem effective_proxy_equal_time_signed_head_budget {u X : ℝ}
    (hu : 0≤u) (hX : 1≤X) (huX : 2*u≤X) (k : ℕ) :
    effectiveHeadBudget 2 0 u k≤(k:ℝ)*X^k := by
  unfold effectiveHeadBudget
  simp only [sub_zero]
  calc
    _ ≤ ∑ _ ∈ Finset.range k,X^k := by
      apply Finset.sum_le_sum
      intro j hj
      have hFac : (1:ℝ)≤j.factorial := by
        exact_mod_cast (show (1:ℕ)≤j.factorial from Nat.factorial_pos j)
      have hPow : (2*u)^j≤X^k :=
        (pow_le_pow_left₀ (by positivity : 0≤2*u) huX j).trans
          (pow_le_pow_right₀ hX (Nat.le_of_lt (Finset.mem_range.mp hj)))
      have hJ : 0≤(2*u)^j := by positivity
      exact (div_le_self hJ hFac).trans hPow
    _ = _ := by simp [nsmul_eq_mul]

theorem effective_proxy_equal_time_signed_spoke_cost
    {u X J P : ℝ} (hu : 0≤u) (hX : 1≤X) (huX : 2*u≤X)
    (hJ : 0≤J) (hP : 0≤P) (k : ℕ) :
    (32*J*(P*(u^k/(k.factorial:ℝ))+effectiveHeadBudget 2 0 u k*(u^k/(k.factorial:ℝ)))) *
      min (u*(Real.exp u-1)) (u*(Real.exp u-1)) ≤
    (32*J*(P+(k:ℝ)*X^k))*X^(k+1)*Real.exp u := by
  have hX0 : 0≤X := zero_le_one.trans hX
  have hu' : u≤X := by linarith
  have hF : (1:ℝ)≤k.factorial := by
    exact_mod_cast (show (1:ℕ)≤k.factorial from Nat.factorial_pos k)
  have hPow : u^k/(k.factorial:ℝ)≤X^k :=
    (div_le_self (pow_nonneg hu _) hF).trans (pow_le_pow_left₀ hu hu' k)
  have hPow0 : 0≤u^k/(k.factorial:ℝ) := by positivity
  have hFac := effective_proxy_equal_time_signed_head_budget hu hX huX k
  have hBound : P*(u^k/(k.factorial:ℝ)) + effectiveHeadBudget 2 0 u k*(u^k/(k.factorial:ℝ)) ≤
      (P+(k:ℝ)*X^k)*X^k := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hPow hP)
      (mul_le_mul hFac hPow hPow0 (by positivity))
  have hE0 : 0≤Real.exp u-1 := sub_nonneg.mpr (Real.one_le_exp hu)
  have hE : u*(Real.exp u-1)≤X*Real.exp u :=
    mul_le_mul hu' (by linarith) hE0 hX0
  rw [min_self]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hBound (by positivity))
    hE (mul_nonneg hu hE0) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

/-- A single shared clock has the same signed scale with one
less fixed phase polynomial. -/
theorem effective_proxy_equal_time_signed_face_cost
    {u X J P : ℝ} (hu : 0≤u) (hX : 1≤X) (huX : 2*u≤X)
    (hJ : 0≤J) (hP : 0≤P) (k : ℕ) :
    (4*J*(P*(u^k/(k.factorial:ℝ))+effectiveHeadBudget 2 0 u k*(u^k/(k.factorial:ℝ)))) *
      (Real.exp u-1) ≤
    (4*J*(P+(k:ℝ)*X^k))*X^k*Real.exp u := by
  have hu' : u≤X := by linarith
  have hF : (1:ℝ)≤k.factorial := by
    exact_mod_cast (show (1:ℕ)≤k.factorial from Nat.factorial_pos k)
  have hPow : u^k/(k.factorial:ℝ)≤X^k :=
    (div_le_self (pow_nonneg hu _) hF).trans (pow_le_pow_left₀ hu hu' k)
  have hPow0 : 0≤u^k/(k.factorial:ℝ) := by positivity
  have hFac := effective_proxy_equal_time_signed_head_budget hu hX huX k
  have hBound : P*(u^k/(k.factorial:ℝ)) + effectiveHeadBudget 2 0 u k*(u^k/(k.factorial:ℝ)) ≤
      (P+(k:ℝ)*X^k)*X^k := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hPow hP)
      (mul_le_mul hFac hPow hPow0 (by positivity))
  have hE0 : 0≤Real.exp u-1 := sub_nonneg.mpr (Real.one_le_exp hu)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hBound (by positivity))
    (sub_le_self _ zero_le_one) hE0 (by positivity)).trans_eq ?_
  ring

#print axioms effective_proxy_equal_time_signed_face_cost
#print axioms effective_proxy_equal_time_signed_head_budget
#print axioms effective_proxy_equal_time_signed_spoke_cost
end
end JSP960.TrueFourCycle

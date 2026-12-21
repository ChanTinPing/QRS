module

public import TrueFourCycleIndependentOffShortActualFiniteRowExpandPorts
@[expose] public section
namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- A fixed omitted head costs only a polynomial in the clock. -/
theorem off_short_fixed_head_clock_budget (B : ℕ) (x : ℝ) (hx : 0≤x) :
    (∑ k∈range B,x^k/(k.factorial:ℝ)) ≤ (B:ℝ)*(max 1 x)^B := by
  calc
    _ ≤ ∑ _k∈range B,(max 1 x)^B := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k≤B := (Finset.mem_range.mp hk).le
      have hFac : (1:ℝ)≤k.factorial := by exact_mod_cast (Nat.factorial_pos k)
      calc
        _ ≤ x^k := (div_le_iff₀ (by positivity)).mpr (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hFac (pow_nonneg hx k))
        _ ≤ (max 1 x)^k := pow_le_pow_left₀ hx (le_max_right _ _) _
        _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hk'
    _ = _ := by simp

end
end JSP960.TrueFourCycle
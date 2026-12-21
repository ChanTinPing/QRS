module

public import TrueFourCycleIndependentOffNativeSharedUnequalForcedPlans
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Enumerate layouts by total positive count u, then trunk k.
With the real forced-arm cap 2^(k+3), all arm splits at fixed k
give exactly the binomial 2^(u-k), not one extra factor per arm. -/
theorem off_native_shared_unequal_forced_clock_sum (J : ℕ) (x : ℝ) (hx : 0≤x) :
    (∑ u∈range (J+1),∑ k∈range (u+1),
      ∑ a∈range (u-k+1),(2:ℝ)^(k+3)*((u-k).choose a:ℝ)*
        (x^u/(u.factorial:ℝ)))≤
      8*((J:ℝ)+1)*Real.exp (2*x) := by
  have hTerm (u k : ℕ) (hk : k∈range (u+1)) :
      (∑ a∈range (u-k+1),(2:ℝ)^(k+3)*((u-k).choose a:ℝ)*
        (x^u/(u.factorial:ℝ)))=8*((2*x)^u/(u.factorial:ℝ)) := by
    have hB : (∑ a∈range (u-k+1),((u-k).choose a:ℝ))=(2:ℝ)^(u-k) := by
      exact_mod_cast Nat.sum_range_choose (u-k)
    calc
      _ = (2:ℝ)^(k+3)*(∑ a∈range (u-k+1),((u-k).choose a:ℝ))*
          (x^u/(u.factorial:ℝ)) := by rw [Finset.mul_sum,Finset.sum_mul]
      _ = _ := by
        rw [hB,←pow_add,show k+3+(u-k)=u+3 by have := mem_range.mp hk; omega,
          pow_add,mul_pow]
        norm_num
        ring
  calc
    _ = ∑ u∈range (J+1),((u:ℝ)+1)*(8*((2*x)^u/(u.factorial:ℝ))) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [show (∑ k∈range (u+1),∑ a∈range (u-k+1),(2:ℝ)^(k+3)*((u-k).choose a:ℝ)*
        (x^u/(u.factorial:ℝ)))=∑ _k∈range (u+1),8*((2*x)^u/(u.factorial:ℝ)) from
          Finset.sum_congr rfl (fun k hk=>hTerm u k hk)]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ ∑ u∈range (J+1),(8*((J:ℝ)+1))*((2*x)^u/(u.factorial:ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have hU : (u:ℝ)≤J := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hu))
      have hp : 0≤8*((2*x)^u/(u.factorial:ℝ)) := by positivity
      exact (mul_le_mul_of_nonneg_right (add_le_add_right hU 1) hp).trans_eq (by ring)
    _ = _ * (∑ u∈range (J+1),(2*x)^u/(u.factorial:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

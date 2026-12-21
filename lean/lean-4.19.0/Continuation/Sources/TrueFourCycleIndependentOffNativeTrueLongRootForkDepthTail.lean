module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkClosedBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Uniform finite tail of the actual signed-root clock series.
Exponential tilting gives 2^-J without a factorial approximation.
One can then pass to the ordinary exponential limit, or use the
bound directly when comparing two possible common atlas depths. -/
theorem off_native_root_signed_clock_finite_tail (J M : ℕ) (hJM : J≤M)
    (x : ℝ) :
    |(∑ j∈range M,x^j/(j.factorial:ℝ))-(∑ j∈range J,x^j/(j.factorial:ℝ))|≤
      ((2:ℝ)^J)⁻¹*Real.exp (2 * |x|) := by
  rw [Finset.sum_range_sub_sum_range hJM]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hJ : 0<(2:ℝ)^J := by positivity
  have hTerm (j : ℕ) (hj : J≤j) :
      |x^j/(j.factorial:ℝ)|≤((2:ℝ)^J)⁻¹*((2 * |x|)^j/(j.factorial:ℝ)) := by
    rw [abs_div,abs_pow,Nat.abs_cast]
    have hF : 0<(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
    have hp : 0≤|x|^j := by positivity
    calc
      _ = ((2:ℝ)^J)⁻¹*((2:ℝ)^J*(|x|^j/(j.factorial:ℝ))) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hJ.le)
        rw [←mul_div_assoc,mul_pow]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hp) hF.le
  calc
    _ ≤ ∑ j∈(range M).filter (fun j=>J≤j),
        ((2:ℝ)^J)⁻¹*((2 * |x|)^j/(j.factorial:ℝ)) :=
      sum_le_sum fun j hj=>hTerm j (mem_filter.mp hj).2
    _ ≤ _ := by
      rw [←mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hJ.le)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)).trans
        (Real.sum_le_exp_of_nonneg (by positivity) _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

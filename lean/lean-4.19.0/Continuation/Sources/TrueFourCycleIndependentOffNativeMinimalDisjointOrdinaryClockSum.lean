module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOrdinaryActualChart
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Six honest direction possibilities add only a polynomial
factor to the single-width clock budget; there is no second
exponential clock volume on an ordinary-linked branch. -/
theorem off_native_minimal_six_slot_clock_sum (J : ℕ) (x : ℝ) (hx : 0≤x) :
    (∑ u∈range (J+1),∑ k∈range (u+1),∑ a∈range (u-k+1),
      (2:ℝ)^(k+1)*((u:ℝ)+1)^6*((u-k).choose a:ℝ)*(x^u/(u.factorial:ℝ))) ≤
      8*((J:ℝ)+1)^7*Real.exp (2*x) := by
  let M : ℝ := ((J:ℝ)+1)^6
  have hM : 0≤M := by unfold M; positivity
  have hBin := off_native_shared_unequal_forced_clock_sum J x hx
  calc
    _ ≤ ∑ u∈range (J+1),∑ k∈range (u+1),∑ a∈range (u-k+1),
        M*((2:ℝ)^(k+3)*((u-k).choose a:ℝ)*(x^u/(u.factorial:ℝ))) := by
      apply sum_le_sum
      intro u hu
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro a _
      have huR : (u:ℝ)≤J := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hu)
      have hP : ((u:ℝ)+1)^6≤M := by
        unfold M
        exact pow_le_pow_left₀ (by positivity) (by linarith) 6
      have h2 : (2:ℝ)^(k+1)≤(2:ℝ)^(k+3) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [show M*((2:ℝ)^(k+3)*((u-k).choose a:ℝ)*(x^u/(u.factorial:ℝ)))=
          (2:ℝ)^(k+3)*M*((u-k).choose a:ℝ)*(x^u/(u.factorial:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul h2 hP (by positivity) (by positivity)) (by positivity))
        (by positivity)
    _ ≤ M*(8*((J:ℝ)+1)*Real.exp (2*x)) := by
      simp only [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hBin hM
    _ = _ := by unfold M; rw [pow_succ]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleFreshShortWheelExponent
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Once each actual atlas occurrence has been decoded into its fixed
physical wheel support, this is the exact counting cost. Neither disjoint
support nor independence among the supported events is needed. -/
theorem off_fresh_short_wheel_roster_payment
    {X : Type*} (R : Finset X) (f : X → ℝ) (n p P : ℝ)
    (m : ℕ) (hp : 0≤p) (hP : 0≤P)
    (hCard : (R.card:ℝ)≤n^(m+1))
    (hPay : ∀ x∈R, f x ≤ P*p^(2*m)) :
    ∑ x∈R, f x ≤ P*n*(n*p^2)^m := by
  calc
    _ ≤ ∑ _x∈R, P*p^(2*m) := Finset.sum_le_sum hPay
    _ = (R.card:ℝ)*(P*p^(2*m)) := by simp
    _ ≤ n^(m+1)*(P*p^(2*m)) :=
      mul_le_mul_of_nonneg_right hCard (mul_nonneg hP (pow_nonneg hp _))
    _ = P*(n^(m+1)*p^(2*m)) := by ring
    _ = P*n*(n*p^2)^m := by rw [off_fresh_short_wheel_scale]; ring

end
end JSP960.TrueFourCycle

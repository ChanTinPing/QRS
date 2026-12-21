module

public import TrueFourCycleFreshShortStoppedWheelSum
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- An m-rim wheel has m+1 labels and 2m seed edges. An extra rim
vertex together with its two incidences increases the scale by h. -/
theorem off_fresh_short_wheel_scale (n p : ℝ) (m : ℕ) :
    n^(m+1)*p^(2*m) = n*(n*p^2)^m := by
  rw [pow_succ,pow_mul,mul_pow]
  ring

/-- Including a real additional local parent vertex and its two edges
has exactly the same exponent as viewing an (m+1)-rim wheel. -/
theorem off_fresh_short_wheel_parent_scale (n p : ℝ) (m : ℕ) :
    n^(m+2)*p^(2*m+2) = n*(n*p^2)^(m+1) := by
  have h := off_fresh_short_wheel_scale n p (m+1)
  simpa only [Nat.mul_succ,Nat.add_assoc] using h

end
end JSP960.TrueFourCycle

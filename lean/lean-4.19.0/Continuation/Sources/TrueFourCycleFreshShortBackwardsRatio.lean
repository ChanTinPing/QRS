module

public import TrueFourCycleFreshShortBackwardsUnion
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- All other steps retain their ordinary upper width; only the tagged
invalid one changes from the host row width to the forced-label width.
The derivative count uses this ratio with signed leading term untouched. -/
theorem off_fresh_short_marked_width_ratio
    (h d : ℝ) (k : ℕ) (hh : 0<h) :
    ((k:ℝ)+1) * (2*d) * (2*h)^k =
      (((k:ℝ)+1)*d/h) * (2*h)^(k+1) := by
  rw [pow_succ]
  field_simp [hh.ne']; ring

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleIndependentOffFreshLongCellsTotal
public import TrueFourCycleIndependentOffOldAnchorClockSum
public import TrueFourCycleIndependentOffFreshSignedCutAssembly
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The fresh long-arm replacement remainder has the same accurate
2^k absolute host envelope as the old marked-anchor roster, but
without the old-tip 1/h charge. Length labels are peeled only after
paying their exact native signed coefficient. -/
theorem off_fresh_paid_family_clock_sum (h β B : ℝ) (hh : 1≤h) (hβ : 0≤β)
    (hB : 0≤B) (d : ℕ) (mass : ℕ→ℕ→ℕ→ℝ)
    (hSmall : degreeGateNormHorizon h*(β-1)≤1)
    (hCell : ∀ m∈range (d+1),∀ k∈range (m+1),∀ l∈range (m-k+1),
      mass m k l≤B*(β^m*((2:ℝ)^k*h^m*degreeGateForkMass h l (m-k-l) k 1))) :
    (∑ m∈range (d+1),∑ k∈range (m+1),∑ l∈range (m-k+1),mass m k l) ≤
      3*B*h*(3+2*degreeGateNormHorizon h)*Real.exp 2 := by
  have hp : 0<h := zero_lt_one.trans_le hh
  have h := off_old_anchor_paid_family_clock_sum h β (B*h) hh hβ
    (mul_nonneg hB hp.le) d mass hSmall (by
      intro m hm k hk l hl
      simpa only [mul_div_cancel_right₀ _ hp.ne'] using hCell m hm k hk l hl)
  exact h.trans_eq (by ring)

#print axioms off_fresh_paid_family_clock_sum
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import CriticalQueryTrueResidualForestChordCollision
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X I : Type*}

/-- A product of replacement kernels transports even rare events
multiplicatively when each replacement has a pointwise relative bound.
The conclusion is not a TV bound divided by an event probability. -/
theorem forest_chord_relative_kernel_transfer (s : Finset X) (J : Finset I)
    (w : X→ℝ) (L : I→X→ℝ) (ε : ℝ)
    (hw : ∀ x∈s,0≤w x)
    (hε1 : ε≤1)
    (hL : ∀ j∈J,∀ x∈s, |L j x-1|≤ε) :
    (1-ε)^J.card*(∑ x∈s,w x) ≤ (∑ x∈s,w x*∏ j∈J,L j x) ∧
    (∑ x∈s,w x*∏ j∈J,L j x) ≤ (1+ε)^J.card*(∑ x∈s,w x) := by
  have hLo : ∀ x∈s, (1-ε)^J.card≤∏ j∈J,L j x := by
    intro x hx
    rw [←Finset.prod_const]
    apply prod_le_prod₀ (fun _ _=>sub_nonneg.mpr hε1)
    intro j hj
    have H := (abs_le.mp (hL j hj x hx)).1
    linarith
  have hHi : ∀ x∈s, (∏ j∈J,L j x)≤(1+ε)^J.card := by
    intro x hx
    rw [←Finset.prod_const]
    apply prod_le_prod₀
    · intro j hj
      have H := (abs_le.mp (hL j hj x hx)).1
      linarith
    · intro j hj
      have H := (abs_le.mp (hL j hj x hx)).2
      linarith
  constructor
  · rw [mul_sum]
    exact sum_le_sum (fun x hx=>by rw [mul_comm _ (w x)]; exact mul_le_mul_of_nonneg_left (hLo x hx) (hw x hx))
  · rw [mul_sum]
    exact sum_le_sum (fun x hx=>by rw [mul_comm _ (w x)]; exact mul_le_mul_of_nonneg_left (hHi x hx) (hw x hx))

end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryTrueResidualForestChordMultiRelative
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- A clean-chord obstruction hitting a marked neighbor from the other
piece is paid *relative to the adjacency event itself*. The endpoint's
neighbor may depend on its own piece endpoint; its conditional atom,
not an unconditional collision probability, is what is needed. -/
theorem forest_chord_conditional_collision (H : Finset X) (f g : X→ℝ)
    (K A : X→X→ℝ) (α : ℝ)
    (hf : ∀ x∈H,0≤f x) (hg : ∀ x∈H,0≤g x)
    (hA : ∀ x∈H,∀ y∈H,0≤A x y)
    (hK : ∀ x∈H,∀ y∈H,K y x≤α) :
    (∑ x∈H,∑ y∈H,f x*g y*A x y*K y x) ≤
       α*(∑ x∈H,∑ y∈H,f x*g y*A x y) := by
  rw [mul_sum]
  refine sum_le_sum (fun x hx=>?_)
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  rw [mul_comm α]
  exact mul_le_mul_of_nonneg_left (hK x hx y hy)
    (mul_nonneg (mul_nonneg (hf x hx) (hg y hy)) (hA x hx y hy))

/-- Common-neighbor upper bounds pay two later endpoint tests conditional
on any history for which the newly exposed atom mass is bounded. -/
theorem forest_chord_two_test_conditional (H : Finset X) (A : X→X→Prop)
    [DecidableRel A] (K : X→ℝ) (x y : X) (α : ℝ)
    (hK : ∀ z∈H,K z≤α)
    (C : ℕ) (hC : (H.filter (fun z=>A x z ∧ A y z)).card≤C)
    (hα : 0≤α) :
    (∑ z ∈ H.filter (fun z=>A x z ∧ A y z), K z)≤(C:ℝ)*α := by
  calc
    _ ≤ ∑ z ∈ H.filter (fun z=>A x z ∧ A y z), α :=
      sum_le_sum (fun z hz=>hK z (mem_filter.mp hz).1)
    _ = (((H.filter (fun z=>A x z ∧ A y z)).card:ℕ):ℝ)*α := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hα

end
end JSP960.CriticalQuery.FixedSample

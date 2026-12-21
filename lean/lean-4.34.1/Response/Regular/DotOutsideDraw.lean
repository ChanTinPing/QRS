module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! A one-edge comparison lemma for drawing from a finite reservoir.
The graph law and the random programs using this estimate are separate. -/

open Finset
noncomputable section
namespace Response.Regular.DotOuter

variable {J : Type} [DecidableEq J]

def iidDraw (s : Finset J) (f : J → J → ℝ) : ℝ :=
  (∑ x ∈ s, ∑ y ∈ s, f x y) / (s.card:ℝ) ^ 2

def distinctDraw (s : Finset J) (f : J → J → ℝ) : ℝ :=
  (∑ x ∈ s, ∑ y ∈ s.erase x, f x y) /
    ((s.card:ℝ) * ((s.card:ℝ) - 1))

/-- The cost of keeping two drawn physical sockets distinct. -/
theorem distinct_le_iid {s : Finset J} (hs : 1 < s.card) (f : J → J → ℝ)
    {U : ℝ} (hf : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ f x y ∧ f x y ≤ U) :
    distinctDraw s f ≤ iidDraw s f + U / ((s.card:ℝ) - 1) := by
  have hc : (1:ℝ) < s.card := by exact_mod_cast hs
  have hcp : (0:ℝ) < s.card := by linarith
  have hc1 : (0:ℝ) < (s.card:ℝ) - 1 := by linarith
  have hsub : (∑ x ∈ s, ∑ y ∈ s.erase x, f x y) ≤ ∑ x ∈ s, ∑ y ∈ s, f x y := by
    apply sum_le_sum
    intro x hx
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun y hy _ => (hf x hx y hy).1
  have hsum : (∑ x ∈ s, ∑ y ∈ s, f x y) ≤ (s.card:ℝ) ^ 2 * U := by
    calc
      _ ≤ ∑ x ∈ s, ∑ _y ∈ s, U :=
        sum_le_sum fun x hx => sum_le_sum fun y hy => (hf x hx y hy).2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
  unfold distinctDraw iidDraw
  calc
    _ ≤ (∑ x ∈ s, ∑ y ∈ s, f x y) / ((s.card:ℝ)*((s.card:ℝ)-1)) :=
      div_le_div_of_nonneg_right hsub (mul_nonneg hcp.le hc1.le)
    _ = (∑ x ∈ s, ∑ y ∈ s, f x y) / (s.card:ℝ)^2 +
          ((∑ x ∈ s, ∑ y ∈ s, f x y) / (s.card:ℝ)^2) / ((s.card:ℝ)-1) := by
      field_simp
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      apply div_le_div_of_nonneg_right _ hc1.le
      exact (div_le_iff₀ (pow_pos hcp 2)).mpr (by simpa [mul_comm] using hsum)

/-- Any iid two-versus-one test continues to work up to a relative cost
when the real two-endpoint trial must draw without replacement. -/
theorem relative_distinct {s : Finset J} (hs : 1 < s.card) (f : J → J → ℝ)
    {U a B C : ℝ} (ha : 0 < a)
    (hf : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ f x y ∧ f x y ≤ U)
    (iid : (iidDraw s f + C) / 2 ≤ B) (preserve : a * U ≤ B) :
    (distinctDraw s f + C) / 2 ≤ (1 + 1 / (2*a*((s.card:ℝ)-1))) * B := by
  have hc : (1:ℝ) < s.card := by exact_mod_cast hs
  have hc1 : (0:ℝ) < (s.card:ℝ)-1 := by linarith
  have hu : U ≤ B/a := (le_div_iff₀ ha).mpr (by simpa [mul_comm] using preserve)
  have rU := div_le_div_of_nonneg_right hu hc1.le
  have step := distinct_le_iid hs f hf
  have he : (1 / (2*a*((s.card:ℝ)-1))) * B = B/a/((s.card:ℝ)-1)/2 := by
    field_simp
  rw [add_mul, one_mul, he]
  linarith

#print axioms distinct_le_iid
#print axioms relative_distinct
end Response.Regular.DotOuter

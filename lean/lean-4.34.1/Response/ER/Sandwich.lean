module

public import Response.ER.Slice
public import Response.ER.Variance
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Fixed
variable {I : Type} [DecidableEq I] {s : Finset I} {f : Finset I → ℝ}
  {a : ℕ} {p r : ℝ}

theorem sandwich (hf : Antitone f) (hb : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (ha : a ≤ s.card)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r) :
    (a+r ≤ s.card*p → coin s p f ≤ atSize s f a + s.card*p*(1-p)/r^2) ∧
    (s.card*p+r ≤ a → atSize s f a ≤ coin s p f + s.card*p*(1-p)/r^2) := by
  rw [mixture s p f,div_eq_inv_mul]
  have cost (t : Finset I) (h : r^2 ≤ ((t.card:ℝ)-s.card*p)^2) :
      1 ≤ (r^2)⁻¹ * ((t.card:ℝ)-s.card*p)^2 := by
    rwa [le_inv_mul_iff₀ (by positivity : 0 < r^2),mul_one]
  constructor
  · intro h
    have hx := compare s p (f := fun t => atSize s f t.card) (g := fun _ => atSize s f a)
      (c := (r^2)⁻¹) hp
    rw [constant] at hx
    apply hx
    intro t ht
    by_cases he : a ≤ t.card
    · exact (monotone s hf he (card_le_card ht)).trans (le_add_of_nonneg_right (by positivity))
    have hs : (t.card:ℝ) ≤ a := by exact_mod_cast le_of_not_ge he
    apply (bounds s hb t.card).2.trans
    apply le_add_of_nonneg_of_le (bounds s hb a).1
    apply cost
    nlinarith
  intro h
  have hx := compare s p (g := fun t => atSize s f t.card) (f := fun _ => atSize s f a)
    (c := (r^2)⁻¹) hp
  rw [constant] at hx
  apply hx
  intro t _
  by_cases he : t.card ≤ a
  · exact (monotone s hf he ha).trans (le_add_of_nonneg_right (by positivity))
  have hs : (a:ℝ) ≤ t.card := by exact_mod_cast le_of_not_ge he
  apply (bounds s hb a).2.trans
  apply le_add_of_nonneg_of_le (bounds s hb t.card).1
  apply cost
  nlinarith

theorem pairs_size (n : ℕ) : (pairs n).card * 2 = n * (n-1) := by
  have hc (j : Fin n) : (∑ i : Fin n, if i < j then 1 else 0) = j.val := by
    have he : univ.filter (fun i : Fin n => i < j) = Iio j := by ext; simp
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,Fin.card_Iio,mul_one]
    rfl
  rw [pairs,card_filter,Fintype.sum_prod_type,sum_comm]
  simp only [hc]
  rw [← sum_range_id_mul_two n]
  congr 1
  rw [sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]

def chance (k n : ℕ) (d : ℝ) := atSize (pairs n) (good k) ⌊d*n/2⌋₊

theorem good_bounds (k n : ℕ) (t : Edges n) : good k t ∈ Set.Icc (0:ℝ) 1 := by
  unfold good; split <;> simp
end Response.ER.Fixed

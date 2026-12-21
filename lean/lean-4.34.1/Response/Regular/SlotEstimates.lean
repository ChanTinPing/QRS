module

public import Response.Regular.SlotLaws
public import Response.Regular.SlotTrace
@[expose] public section

open Real Finset Matrix
noncomputable section
namespace Response.Regular.Slot.Read
variable {C : Type} [Fintype C] [LinearOrder C] {v w : Labels C → ℝ} (o : C)

structure Bounds (k n : ℕ) (D b c : ℝ) : Prop where
  large : 20 ≤ (k:ℝ)
  small : (n:ℝ) * (20/(k:ℝ)^2) < 1
  rare : 0 ≤ D ∧ (k:ℝ)*D ≤ 20/(k:ℝ)^2
  row : 0 ≤ b ∧ b ≤ 2/k
  binary : |(k:ℝ)*c-b| ≤ 20/(k:ℝ)^2

variable {n : ℕ} {D b c : ℝ} (h : Bounds (Fintype.card C) n D b c)

include h

theorem control (i : Labels C) :
    |eigen o D b c i| ≤ 2/(Fintype.card C:ℝ) ∧ eigen o D b c i ≤ 20/(Fintype.card C:ℝ)^2 := by
  let k := (Fintype.card C:ℝ)
  have size : 20 ≤ k := h.large
  have pos : 0 < k := by linarith
  have comp : 20/(k:ℝ)^2 ≤ 2/k := by field_simp; linarith
  have small {u : ℝ} (a : |u| ≤ 20/(k:ℝ)^2) : |u| ≤ 2/k ∧ u ≤ 20/(k:ℝ)^2 :=
    ⟨a.trans comp,(le_abs_self _).trans a⟩
  have a : D ≤ 20/(k:ℝ)^2 := (le_mul_of_one_le_left h.rare.1 (by linarith : 1 ≤ k)).trans h.rare.2
  have q := h.rare.1
  have ad : |D| ≤ 20/(k:ℝ)^2 := by rwa [abs_of_nonneg q]
  have bd : |-D| ≤ 20/(k:ℝ)^2 := by rwa [abs_neg]
  rcases i with ⟨_|i,_|j⟩
  · exact small (by rw [eigen,abs_zero]; positivity)
  · rw [eigen]
    split
    · exact small h.binary
    exact ⟨by rw [abs_neg,abs_of_nonneg h.row.1]; exact h.row.2,
      (neg_nonpos.mpr h.row.1).trans (by positivity)⟩
  · rw [eigen]
    split
    · apply small
      change |(k-1)*D| ≤ _
      rw [abs_of_nonneg (mul_nonneg (by linarith) q)]
      exact (mul_le_mul_of_nonneg_right (sub_le_self k zero_le_one) q).trans h.rare.2
    exact small bd
  · rw [eigen]
    split_ifs
    · exact small (by rw [abs_zero]; positivity)
    · exact small ad
    exact small bd

theorem conditions :
    (∀ i, n*eigen o D b c i < 1) ∧
    (∀ i j, |n*eigen o D b c i*eigen o D b c j| < 1) := by
  refine ⟨fun i => (mul_le_mul_of_nonneg_left (control o h i).2 (by positivity)).trans_lt h.small,?_⟩
  intro i j
  rw [mul_assoc,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.small
  refine (mul_le_mul (control o h i).1 (control o h j).1 (abs_nonneg _) (by positivity)).trans ?_
  rw [← sq,div_pow]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end Response.Regular.Slot.Read

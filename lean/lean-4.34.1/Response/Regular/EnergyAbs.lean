module

public import Response.Regular.WordMargins
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The hard block controls both signs. No correction term from wildcard
coordinates is needed in Warning II (4). -/
theorem energy_abs {δ : Option C → Option C → ℝ} (hr : ∀ i, ∑ j, δ i j = 0)
    (hc : ∀ j, ∑ i, δ i j = 0) {q p : ℝ} (hp : 1-p ≠ 0)
    (hq : 0 ≤ q) (hs : p^2 * Fintype.card C ≤ 1) :
    |energy (kernel q p) δ| ≤ (q/(1-p)^2)^2 *
      ∑ b : C, ∑ a : C, δ (some a) (some b)^2 := by
  refine abs_le.mpr ⟨?_,energy_upper hr hc hp hq hs⟩
  have hsums : ∑ i, rowSums δ i = 0 := by
    unfold rowSums hardSum
    rw [Finset.sum_comm]; simp [hc]
  have hA := div_nonneg hq (sq_nonneg (1-p))
  have hn : (∑ b : C, pairing (kernel q p) (col δ b) (col δ b)) ≤ 0 :=
    Finset.sum_nonpos fun b _ => pair_nonpos (hc (some b)) hp hq hs
  have h : p^2 * (∑ a : C, rowSums δ (some a)^2) ≤
      ∑ b : C, ∑ a : C, δ (some a) (some b)^2 := by
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ =>
      (mul_le_mul_of_nonneg_left (cauchy_hard (δ (some a))) (sq_nonneg p)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
      (one_mul _)
  rw [energy_identity hr hp, pow_two (q/(1-p)^2), mul_assoc,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hA
  refine le_trans ?_ (sub_le_sub le_rfl hn)
  rw [sub_zero]
  rw [centered hsums hsums hp,← pow_two,mul_left_comm (p^2),← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [mul_sub]
  simp only [← pow_two]
  linarith only [h,mul_nonneg (sq_nonneg p) (mul_nonneg (sq_nonneg p)
      (sq_nonneg (hardSum (rowSums δ))))]

end Response.Regular

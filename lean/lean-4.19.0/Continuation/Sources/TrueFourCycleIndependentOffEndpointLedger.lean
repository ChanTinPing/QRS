module

public import TrueFourCyclePrefixSignedGradientPairing
@[expose] public section

/-! Draft numerical adapter for the exact fixed-density independent OFF
comparison. No compile receipt. The signed Taylor identity and the true
rank events are upstream inputs; the square and row estimates are proved
here without a pointwise estimate for M-Q. -/
namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem endpoint_predictor_square_sum_le {V : Type*} [Fintype V]
    (M Q : V → V → ℝ) {b : ℝ}
    (hM : ∀ x y, 0 ≤ M x y ∧ M x y ≤ b)
    (hQ : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ b) :
    (∑ x, ∑ y, (M x y-Q x y)^2) ≤ b * (∑ x, ∑ y, |M x y-Q x y|) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  obtain ⟨hm₀, hm₁⟩ := hM x y
  obtain ⟨hq₀, hq₁⟩ := hQ x y
  have hab : |M x y-Q x y| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    (M x y-Q x y)^2 = |M x y-Q x y| * |M x y-Q x y| := by rw [← pow_two, sq_abs]
    _ ≤ b * |M x y-Q x y| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)

theorem endpoint_centered_row_square_sum_le {V : Type*} [Fintype V]
    (P q₀ : V → V → ℝ) {b d q : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hp : ∀ x y, 0 ≤ P x y ∧ P x y ≤ b)
    (hc : ∀ x y, 0 ≤ q₀ x y ∧ q₀ x y ≤ q)
    (hd : ∀ x, (∑ y, P x y) ≤ d) (x : V) :
    (∑ y, (P x y-q₀ x y)^2) ≤ b*d + (Fintype.card V : ℝ)*q^2 := by
  calc
    (∑ y, (P x y-q₀ x y)^2) ≤ ∑ y, (b*P x y+q^2) := by
      apply Finset.sum_le_sum
      intro y _
      obtain ⟨hp₀, hp₁⟩ := hp x y
      obtain ⟨hc₀, hc₁⟩ := hc x y
      nlinarith [mul_nonneg hp₀ hc₀,
        mul_nonneg hp₀ (sub_nonneg.mpr hp₁),
        mul_nonneg (sub_nonneg.mpr hc₁) (add_nonneg hq hc₀)]
    _ = b*(∑ y, P x y)+(Fintype.card V : ℝ)*q^2 := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (hd x) hb) _

theorem endpoint_gram_lower_from_row_and_pairing
    {JM JQ linear row sq b l G : ℝ}
    (hrow₀ : 0 ≤ row) (_hb : 0 ≤ b)
    (hSq : sq ≤ b*l) (hLin : |linear| ≤ G*l)
    (hTaylor : JQ + 4*linear - 12*row*sq ≤ JM) :
    JQ - (4*G+12*row*b)*l ≤ JM := by
  have hlay : -(G*l) ≤ linear := (abs_le.mp hLin).1
  have hs := mul_le_mul_of_nonneg_left hSq (show 0 ≤ 12*row by positivity)
  nlinarith only [hTaylor, hlay, hs]

/-- Scalar row expansion; hCS is finite real-vector Cauchy--Schwarz
on b+(b+r) and r, using endpoint row square-norm ceiling A. -/
theorem endpoint_row_quartic_loss
    {s t u w A : ℝ} (hA : s ≤ A) (hw : 0 ≤ w)
    (ht : t = s+2*u+w) (hCS : (2*u+w)^2 ≤ 4*A*w) :
    t^2-s^2-4*s*u ≤ 6*A*w := by
  calc
    t^2-s^2-4*s*u = 2*s*w+(2*u+w)^2 := by rw [ht]; ring
    _ ≤ 2*A*w+4*A*w := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hw) hCS
    _ = 6*A*w := by ring

theorem endpoint_entry_quartic_remainder_nonneg (b r : ℝ) :
    0 ≤ (b+r)^4-b^4-4*b^3*r := by
  calc
    0 ≤ (2*b*r+r^2)^2+2*b^2*r^2 := by positivity
    _ = (b+r)^4-b^4-4*b^3*r := by ring

#print axioms endpoint_row_quartic_loss
#print axioms endpoint_entry_quartic_remainder_nonneg
#print axioms endpoint_predictor_square_sum_le
#print axioms endpoint_centered_row_square_sum_le
#print axioms endpoint_gram_lower_from_row_and_pairing

end
end JSP960.TrueFourCycle

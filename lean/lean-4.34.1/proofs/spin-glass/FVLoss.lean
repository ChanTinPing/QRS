module

public import ChainOrder
@[expose] public section

/-!
# Loss from a small set of exceptional pairs

A far pair has a common error bound. Near pairs are paid for in
the two orientations by a nonnegative row penalty. There are no
independence hypotheses on the overlaps.
-/

namespace FVLoss
open MeasureTheory BlockLoss Real
noncomputable section

variable {I Ω : Type} [Fintype I] [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weighted {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {P G : I → I → ℝ} {a c : ℝ} (hr : ∀ i, ∑ j, w j * P i j ≤ a)
    (hg : ∀ i j, G i j ≤ c + P i j + P j i) :
    ∑ i, ∑ j, w i * w j * G i j ≤ c + 2 * a := by
  have h₁ : ∑ i, ∑ j, w i * w j * P i j ≤ a := by
    calc
      _ = ∑ i, w i * (∑ j, w j * P i j) := by simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i, w i * a :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hw i)
      _ = a := by rw [← Finset.sum_mul, hs, one_mul]
  have h₂ : ∑ i, ∑ j, w i * w j * P j i ≤ a := by
    rw [Finset.sum_comm]
    convert h₁ using 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₃ : ∑ i, ∑ j, w i * w j * c = c := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one, one_mul]
  calc
    _ ≤ ∑ i, ∑ j, w i * w j * (c + P i j + P j i) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hg i j) (mul_nonneg (hw i) (hw j))
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      linarith

theorem loss_bound {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {q : Ω → I → ℝ} {P : I → I → ℝ} {a c : ℝ}
    (hr : ∀ i, ∑ j, w j * P i j ≤ a)
    (hp : ∀ i j, (∫ x, neg (q x i * q x j) ∂μ) ≤ c + P i j + P j i) :
    (∫ x, loss w (q x) ∂μ) ≤ √(2 * (c + 2 * a)) := by
  let F (x : Ω) := loss w (q x)
  let m := ∫ x, F x ∂μ
  have hv : m ^ 2 ≤ ∫ x, F x ^ 2 ∂μ := by
    have h : (∫ x, (2*m)*F x - m^2 ∂μ) ≤ (∫ x, F x^2 ∂μ) := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro x
      change 2*m*F x - m^2 ≤ F x^2
      nlinarith [sq_nonneg (F x - m)]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, one_smul] at h
    change 2*m*m - m^2 ≤ _ at h
    linarith
  let g (i j : I) (x : Ω) := w i * w j * neg (q x i * q x j)
  apply le_sqrt_of_sq_le
  refine hv.trans ?_
  calc
    _ ≤ ∫ x, 2 * (∑ i, ∑ j, g i j x) ∂μ := by
      exact integral_mono Integrable.of_finite Integrable.of_finite
        (fun x => loss_sq hw (q x))
    _ = 2 * (∑ i, ∑ j, w i * w j * (∫ x, neg (q x i * q x j) ∂μ)) := by
      rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted hw hs hr hp) (by norm_num)

theorem worst [Nonempty I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {q : Ω → I → ℝ} {P : I → I → ℝ} {a c : ℝ}
    (hr : ∀ i, ∑ j, w j * P i j ≤ a)
    (hp : ∀ i j, (∫ x, neg (q x i * q x j) ∂μ) ≤ c + P i j + P j i) :
    ∃ i, (∫ x, 1 - |avg w (q x)| ∂μ) ≤
      (∫ x, 1 - |q x i| ∂μ) + √(2 * (c + 2 * a)) := by
  let F (i : I) (x : Ω) := 1 - |q x i|
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ∫ x, F i x ∂μ) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have he (x : Ω) : 1 - |avg w (q x)| =
      (∑ j, w j * F j x) + loss w (q x) := by
    simp only [F, loss, mag, mul_sub, mul_one, Finset.sum_sub_distrib, hs]
    ring
  simp only [he]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine add_le_add ?_ (loss_bound hw hs hr hp)
  simp only [integral_const_mul]
  calc
    _ ≤ ∑ j, w j * (∫ x, F i x ∂μ) := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hi j hj) (hw j)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

end
end FVLoss

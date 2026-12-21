module

public import SATReverseCompatibility
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

open scoped BigOperators

namespace Response.SATModel.ReverseReport
open Finset

noncomputable section

variable {Y : Type*} [Fintype Y]

def meanCompat (w y : Y → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i * compat x (y i)

/-- Absolute expectation against any finite coupling is bounded by the
expectation of an atomwise envelope. -/
theorem abs_mean_le (w f u : Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, |f i| ≤ u i) :
    |∑ i, w i * f i| ≤ ∑ i, w i * u i := by
  calc
    _ ≤ ∑ i, |w i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hu i) (hw i)

theorem meanCompat_one_le (w y : Y → ℝ) (hw : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (x δ : ℝ) (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1-δ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    1 ≤ meanCompat w y x := by
  have h := sum_le_sum (s := (univ : Finset Y)) (fun i _ =>
    mul_le_mul_of_nonneg_left (compat_bounds hδ hx hxδ (hy i).1 (hy i).2).1 (hw i))
  simpa only [mul_one,unit,meanCompat] using h

theorem abs_meanCompat_change_left (w y : Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (unit : ∑ i, w i = 1) (x t δ : ℝ) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hxδ : x ≤ 1-δ) (ht : 0 ≤ t) (htδ : t ≤ 1-δ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    |meanCompat w y x - meanCompat w y t| ≤ δ⁻¹ ^ 2 * |x-t| := by
  rw [meanCompat,meanCompat,← sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ i : Y, w i * (δ⁻¹ ^ 2 * |x-t|) :=
      abs_mean_le _ _ _ hw (fun i =>
        compat_change_left_le hδ hx hxδ ht htδ (hy i).1 (hy i).2)
    _ = _ := by rw [← sum_mul,unit,one_mul]

def displacement (w y z : Y → ℝ) : ℝ := ∑ i, w i * |y i-z i|

theorem displacement_nonneg (w y z : Y → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ displacement w y z :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)

theorem abs_meanCompat_change_right (w y z : Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x δ : ℝ) (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1-δ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    |meanCompat w y x - meanCompat w z x| ≤ δ⁻¹ ^ 2 * displacement w y z := by
  rw [meanCompat,meanCompat,← sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ i : Y, w i * (δ⁻¹ ^ 2 * |y i-z i|) :=
      abs_mean_le _ _ _ hw (fun i =>
        compat_change_right_le hδ hx hxδ (hy i).1 (hy i).2 (hz i).1 (hz i).2)
    _ = _ := by
      unfold displacement
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring

theorem abs_meanCompat_rectangle (w y z : Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x t δ : ℝ) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hxδ : x ≤ 1-δ) (ht : 0 ≤ t) (htδ : t ≤ 1-δ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    |(meanCompat w y x - meanCompat w z x) - (meanCompat w y t - meanCompat w z t)| ≤
      δ⁻¹ ^ 4 * |x-t| * displacement w y z := by
  simp only [meanCompat,← sum_sub_distrib,← mul_sub]
  calc
    _ ≤ ∑ i : Y, w i * (δ⁻¹ ^ 4 * |x-t| * |y i-z i|) :=
      abs_mean_le _ _ _ hw (fun i =>
        compat_rectangle_le hδ hx hxδ ht htδ (hy i).1 (hy i).2 (hz i).1 (hz i).2)
    _ = _ := by
      unfold displacement
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring

/-- Match the normalizing direction using the independent test value t.
The error has a factor of \(|x-t|\); the common retained mass is paid
separately by the entropy lemma. The two reports can read their full
finite labels: the bound sees only the coupling of reverse fields. -/
theorem centered_meanCompat (w y z : Y → ℝ) (hw : ∀ i, 0 ≤ w i)
    (unit : ∑ i, w i = 1) (x t δ : ℝ) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hxδ : x ≤ 1-δ) (ht : 0 ≤ t) (htδ : t ≤ 1-δ)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    |meanCompat w y x - (meanCompat w y t / meanCompat w z t) * meanCompat w z x| ≤
      2 * δ⁻¹ ^ 4 * |x-t| * displacement w y z := by
  have hpos := meanCompat_one_le w z hw unit t δ hδ ht htδ hz
  have hyp : 0 < meanCompat w z t := zero_lt_one.trans_le hpos
  have he :
      meanCompat w y x - (meanCompat w y t / meanCompat w z t) * meanCompat w z x =
        ((meanCompat w y x - meanCompat w z x) - (meanCompat w y t - meanCompat w z t)) +
        (meanCompat w y t - meanCompat w z t) *
          ((meanCompat w z t - meanCompat w z x)/meanCompat w z t) := by
    field_simp [hyp.ne']; ring
  have hleft := abs_meanCompat_change_left w z hw unit t x δ hδ ht htδ hx hxδ hz
  rw [abs_sub_comm t x] at hleft
  have hright := abs_meanCompat_change_right w y z hw t δ hδ ht htδ hy hz
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos hyp]
  calc
    _ ≤ δ⁻¹ ^ 4 * |x-t| * displacement w y z +
        (δ⁻¹ ^ 2 * displacement w y z) * (δ⁻¹ ^ 2 * |x-t|) := by
      apply add_le_add
      · exact abs_meanCompat_rectangle w y z hw x t δ hδ hx hxδ ht htδ hy hz
      · apply mul_le_mul hright _ (div_nonneg (abs_nonneg _) hyp.le)
          (mul_nonneg (sq_nonneg _) (displacement_nonneg w y z hw))
        exact ((div_le_self (abs_nonneg _) hpos)).trans hleft
    _ = _ := by ring

end
end Response.SATModel.ReverseReport

#print axioms Response.SATModel.ReverseReport.centered_meanCompat

module

public import Response.SAT.GMoving
@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace Response.SAT.Barrier
open Trial
variable {X ι : Type} [Fintype ι] {K L : X → X → ℝ}

theorem finite_scale (h : ∀ x : Trial X, form L x x ≤ form K x x)
    (x : ι → X) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ ∑ i, ∑ j, a i*a j*(K (x i) (x j)-L (x i) (x j)) := by
  let B := (∑ i, a i)+1
  have hb : 0 < B := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => ha i) zero_lt_one
  have hu (i : ι) : a i/B ≤ 1 := (div_le_one hb).mpr
    ((single_le_sum (f := a) (fun j _ => ha j) (mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one))
  let y (i : ι) := Trial.mix empty (point (x i)) (a i/B) (div_nonneg (ha i) hb.le) (hu i)
  obtain ⟨z,hz⟩ := finite_trial y univ
  let D := B * (univ : Finset ι).card
  have hz' (f : X → ℝ) : D*z.val f = ∑ i, a i*f (x i) := by
    unfold D
    rw [mul_assoc,hz,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [y,Trial.val,mul_zero,zero_add]
    field_simp
  have he (A : X → X → ℝ) :
      D*(D*form A z z) = ∑ i, ∑ j, a i*a j*A (x i) (x j) := by
    unfold form
    rw [hz',mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,hz',mul_sum]
    simp only [mul_assoc]
  simp only [mul_sub,sum_sub_distrib]
  rw [← he,← he,← mul_sub,← mul_sub,← mul_assoc,← sq]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h z))

end Response.SAT.Barrier
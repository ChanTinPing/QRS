module

public import Response.ERLower.QRSColourSeries
@[expose] public section

/-! The entropy gain is a probability mixture of powers. The powers
at two arguments are ordered together, giving a product lower bound. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset QRSColour

def gain (x : ℝ) := entropyMass (1-x) + x
def weight (j : ℕ) := entropyMonomial j 1

theorem weight_nn (j : ℕ) : 0 ≤ weight j := by unfold weight entropyMonomial; positivity

theorem weight_sum : HasSum weight 1 := by
  unfold weight
  simpa [entropyMass] using entropy_series (z := 1) zero_le_one le_rfl

theorem gain_sum {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun j => weight j * x^(j+2)) (gain x) := by
  apply (entropy_series hx.1 hx.2).congr_fun
  intro j
  simp [weight,entropyMonomial,div_eq_mul_inv,mul_comm]

theorem gain_tail {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun j : ℕ => weight (j+1) * x^(j+3)) (gain x - x^2/2) := by
  have h := (hasSum_nat_add_iff' 1).mpr (gain_sum hx)
  norm_num [weight,entropyMonomial,Function.comp_def] at h ⊢
  convert h using 1
  ring

theorem gain_bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x^2/2 ≤ gain x ∧ gain x ≤ x^2 ∧ gain x - x^2/2 ≤ x^3 := by
  refine ⟨sub_nonneg.mp (hasSum_le (fun j => mul_nonneg (weight_nn _) (pow_nonneg hx.1 _)) hasSum_zero
    (gain_tail hx)),?_,?_⟩
  · have h := weight_sum.mul_right (x^2)
    rw [one_mul] at h
    exact hasSum_le (fun j => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.1 hx.2 (by omega)) (weight_nn _)) (gain_sum hx) h
  · have h := ((hasSum_nat_add_iff' 1).mpr weight_sum).mul_right (x^3)
    refine (hasSum_le (fun j => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.1 hx.2 (by omega)) (weight_nn _)) (gain_tail hx) h).trans ?_
    exact mul_le_of_le_one_left (pow_nonneg hx.1 _) (sub_le_self _ (sum_nonneg fun j _ => weight_nn j))

theorem gain_mul {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    gain x * gain y ≤ gain (x*y) := by
  have hxy : x*y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  have h (m : ℕ) : gain x * y^m + gain y * x^m ≤ gain (x*y) + 1 * (x*y)^m := by
    apply hasSum_le _ (((gain_sum hx).mul_right _).add ((gain_sum hy).mul_right _))
      ((gain_sum hxy).add (weight_sum.mul_right _))
    intro j
    simp only [mul_pow]
    rw [mul_assoc,mul_assoc,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (weight_nn _)
    rcases le_total m (j+2) with h|h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hx.1 hx.2 h))
        (sub_nonneg.mpr (pow_le_pow_of_le_one hy.1 hy.2 h))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hx.1 hx.2 h))
        (sub_nonneg.mpr (pow_le_pow_of_le_one hy.1 hy.2 h))]
  have q := hasSum_le (fun j => by
      simpa only [mul_add,mul_left_comm,one_mul] using
        mul_le_mul_of_nonneg_left (h (j+2)) (weight_nn j))
    (((gain_sum hy).mul_left (gain x)).add ((gain_sum hx).mul_left (gain y)))
    ((weight_sum.mul_right (gain (x*y))).add (gain_sum hxy))
  linarith

theorem gain_block {I : Type} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i, x i ≤ 1) (s : Finset I) :
    ∑ i ∈ s, (gain (x i) - (x i)^2/2) ≤ gain (∑ i, x i) - (∑ i, x i)^2/2 := by
  have lo : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx i
  have hi (i : I) : x i ≤ ∑ i, x i := single_le_sum (fun i _ => hx i) (mem_univ i)
  apply hasSum_le _ (hasSum_sum (s := s) fun i _ =>
    gain_tail ⟨hx i,(hi i).trans h⟩) (gain_tail ⟨lo,h⟩)
  intro j
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_nn _)
  simp_rw [pow_succ' _ (j+2)]
  calc
    _ ≤ ∑ i ∈ s, x i * (∑ i, x i)^(j+2) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i) (hi i) _) (hx i)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ s)
        fun i _ _ => hx i) (pow_nonneg lo _)

#print axioms gain_block
#print axioms gain_mul
end Response.ERLower.Mixed

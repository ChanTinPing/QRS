module

public import Response.SAT.GColumn
@[expose] public section
open MeasureTheory Finset
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
variable {ρ : Law} {d : ℝ} {n N : ℕ}

theorem extend (ρ : Law) (f : ℕ → ℝ) (hn : n < N) :
    act ρ f n = ∑ i ∈ range N, L ρ n i * f i := by
  apply sum_subset (range_mono hn)
  intro i _ hi
  rw [L_zero ρ (by simp at hi; omega : n < i),zero_mul]

theorem square_sum (hr : Live ρ) (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ range N, act ρ f n ^ 2 ≤ ∑ i ∈ range N, image ρ i * (f i ^2/weight i) := by
  calc
    _ ≤ ∑ n ∈ range N, ∑ i ∈ range N,
        L ρ n i * act ρ weight n * (f i^2/weight i) := by
      apply sum_le_sum
      intro n hn
      apply (schwarz ρ f n).trans
      rw [extend ρ (fun i => f i ^ 2 / weight i) (mem_range.mp hn),mul_sum]
      exact le_of_eq (sum_congr rfl fun i _ => by ring)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (mixed_column hr i _) (div_nonneg
        (sq_nonneg _) (weight_pos i).le)

def Bound (ρ : Law) (d : ℝ) (c : ℕ → ℝ) :=
  ∀ i, 2*d*c i*image ρ i ≤ 0.9036*weight i

theorem schur {c : ℕ → ℝ} (hd : 0 ≤ d) (hr : Live ρ) (hc : ∀ i, 0 < c i)
    (h : Bound ρ d c) (N : ℕ) (f : ℕ → ℝ) :
    2*d * ∑ n ∈ range N, act ρ f n ^ 2 ≤ 0.9036 * ∑ i ∈ range N, f i^2/c i := by
  apply (mul_le_mul_of_nonneg_left (square_sum hr N f) (by positivity : 0 ≤ 2*d)).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have := hc i
  have hw := weight_pos i
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg (f i))]
end Response.SAT.Disk.Geo
#print axioms Response.SAT.Disk.Geo.schur

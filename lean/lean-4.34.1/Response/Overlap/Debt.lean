module

public import Response.Overlap.Charge
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Overlap

def divCost (x y : ℝ) := x * log (x/y) - x + y

theorem test {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (t : ℝ) :
    t*x - y*(exp t - 1) ≤ divCost x y := by
  unfold divCost
  rcases hx.eq_or_lt with he|hp
  · rw [← he]
    nlinarith [mul_pos hy (exp_pos t)]
  have h := log_le_sub_one_of_pos (by positivity : 0 < exp t / (x/y))
  rw [log_div (exp_pos _).ne' (by positivity),log_exp] at h
  have e : exp t / (x/y) * x = exp t * y := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hp.le]

variable {I : Type} [Fintype I]
def debt (x : I → ℝ) (j : I) (y : ℝ) :=
  ∑ i ∈ univ.erase j, divCost (x i) y

theorem debt_test {x : I → ℝ} (j : I) (h : ∀ i, 0 ≤ x i) {y : ℝ} (hy : 0 < y)
    (t : ℝ) (T : Finset I) (ht : j ∉ T) :
    t * mass x T - T.card * (y*(exp t - 1)) ≤ debt x j y := by
  unfold mass debt
  rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply (sum_le_sum (fun i _ => test (h i) hy t)).trans
  apply sum_le_sum_of_subset_of_nonneg
  · exact subset_erase.mpr ⟨subset_univ _,ht⟩
  intro i _ _
  simpa using test (h i) hy 0

theorem debt_nonneg {x : I → ℝ} (j : I) (h : ∀ i, 0 ≤ x i) {y : ℝ} (hy : 0 < y) :
    0 ≤ debt x j y := by simpa using debt_test j h hy 0 ∅ (by simp)
end Response.Overlap

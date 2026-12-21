module

public import Response.Regular.Poisson
public import Mathlib.Tactic.Positivity
@[expose] public section

open Filter Real
open scoped Classical
noncomputable section
namespace Response.Regular

theorem credit_point {t L : ℝ} (ht : 0 < t) (hl : 0 < L) (y : ℝ) :
    t^2 * (if y = 0 then 1 else 0) + credit t L 1 y ≤ t^2 + y^2 := by
  unfold credit
  split
  · rename_i eq
    subst y
    rcases le_total t L with h | h
    · nlinarith [show 0 ≤ t^3*L⁻¹ by positivity]
    · have hh : t^2 ≤ t^3*L⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hl]
        nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]
      nlinarith [sq_nonneg L]
  · nlinarith [sq_nonneg (L-y),show 0 ≤ t^3*L⁻¹ by positivity]

variable {Ω B : Type*} [Fintype Ω] [DecidableEq B]

def zeroProb (w Y : Ω → ℝ) := ∑ ω, w ω * (if Y ω = 0 then 1 else 0)
def second (w Y : Ω → ℝ) := ∑ ω, w ω * (Y ω)^2
def cell (w : Ω → ℝ) (X : Ω → B) (b : B) := ∑ ω, if X ω = b then w ω else 0
def biased (w Y : Ω → ℝ) (X : Ω → B) (b : B) := ∑ ω, if X ω = b then w ω * Y ω else 0

/-- A finite likelihood projection. It is enough to retain a finite box
of count vectors, even if the original counts are unbounded. -/
theorem projection (w Y : Ω → ℝ) (X : Ω → B)
    (hw : ∀ ω, 0 ≤ w ω) (norm : ∑ ω, w ω = 1)
    (s : Finset B) (L : B → ℝ) (hl : ∀ b, 0 < L b) {t : ℝ} (ht : 0 < t) :
    t^2 * zeroProb w Y +
      (∑ b ∈ s, credit t (L b) (cell w X b) (biased w Y X b)) ≤
    t^2 + second w Y := by
  have agg (b : B) :
      credit t (L b) (cell w X b) (biased w Y X b) =
      ∑ ω, if X ω = b then w ω * credit t (L b) 1 (Y ω) else 0 := by
    unfold credit cell biased
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    split <;> ring
  simp_rw [agg]
  rw [Finset.sum_comm (s := s)]
  have c : t^2 = ∑ ω, w ω * t^2 := by rw [← Finset.sum_mul, norm, one_mul]
  unfold zeroProb second
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  conv_rhs => lhs; rw [c]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  rw [Finset.sum_ite_eq]
  by_cases h : X ω ∈ s
  · rw [ite_eq_left h, mul_left_comm, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (credit_point ht (hl _) _) (hw ω)
  · rw [ite_eq_right h,add_zero,mul_left_comm,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw ω)
    split <;> nlinarith [sq_nonneg t,sq_nonneg (Y ω)]

end Response.Regular

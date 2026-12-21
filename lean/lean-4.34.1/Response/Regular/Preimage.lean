module

public import Response.Regular.StarSum
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C D : Type*} [Fintype C] [Fintype D]

/-- Replace a coordinate by a wildcard. Only the marginal of the source
and a lower bound on the wildcard slice of the target are needed. -/
theorem replace_one (r μ V : C → D → ℝ) (w : C) {Q : ℝ} (hq : 0 ≤ Q)
    (hm : ∀ i j, 0 ≤ μ i j) (cap : ∀ j, (∑ i, r i j) ≤ Q*μ w j) :
    (∑ i, ∑ j, r i j*(V w j)^2) ≤ Q*(∑ i, ∑ j, μ i j*(V i j)^2) := by
  rw [Finset.sum_comm]
  have u : (∑ i, ∑ j, μ i j*(V i j)^2) ≥ ∑ j, μ w j*(V w j)^2 :=
    Finset.single_le_sum (f:=fun i => ∑ j, μ i j*(V i j)^2)
      (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hm i j) (sq_nonneg _))
      (Finset.mem_univ w)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u hq)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cap j) (sq_nonneg _)

theorem replace_both (r μ V : C → ℝ) (w : C) {Q : ℝ} (hq : 0 ≤ Q)
    (hm : ∀ i, 0 ≤ μ i) (cap : (∑ i, r i) ≤ Q*μ w) :
    (∑ i, r i*(V w)^2) ≤ Q*(∑ i, μ i*(V i)^2) := by
  have u : μ w*(V w)^2 ≤ ∑ i, μ i*(V i)^2 :=
    Finset.single_le_sum (f:=fun i => μ i*(V i)^2) (fun i _ =>
      mul_nonneg (hm i) (sq_nonneg _)) (Finset.mem_univ w)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right cap (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left u hq

private theorem four_sq (x y z w : ℝ) :
    (x+y+z+w)^2 ≤ 4*(x^2+y^2+z^2+w^2) := by
  linarith [sq_nonneg (x-y),sq_nonneg (z-w),sq_nonneg (x+y-z-w)]

/-- Use twice, with the coefficients of A and of the linear term in (15).
X,Y,Z are the two singly changed vectors and the doubly changed vector. -/
theorem four_moments (r A V X Y Z : C → ℝ) (a b c : ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, |A i| ≤ a*V i + b*X i + b*Y i + c*Z i) :
    (∑ i, r i*(A i)^2) ≤ 4*(a^2*(∑ i, r i*(V i)^2) +
      b^2*(∑ i, r i*(X i)^2) + b^2*(∑ i, r i*(Y i)^2) + c^2*(∑ i, r i*(Z i)^2)) := by
  have point (i) : r i*(A i)^2 ≤ 4*(a^2*(r i*(V i)^2) +
      b^2*(r i*(X i)^2) + b^2*(r i*(Y i)^2) + c^2*(r i*(Z i)^2)) := by
    have u := (pow_le_pow_left₀ (abs_nonneg _) (h i) 2).trans (four_sq _ _ _ _)
    rw [sq_abs] at u
    linarith only [mul_le_mul_of_nonneg_left u (hr i)]
  have u := Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using u

end Response.Regular

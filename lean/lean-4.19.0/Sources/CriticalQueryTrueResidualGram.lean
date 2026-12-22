module

public import CriticalQueryTrueResidualHole
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def residualColumnGram (C : V→V→ℝ) (x y : V) : ℝ := ∑ u,C u x*C u y

/-- Uniform over every possible processed set (none of the FIFO's
adaptive geometry is needed once its pointwise Gram bounds are given). -/
theorem residual_centered_column_sum_bound (C : V→V→ℝ) (P : Finset V) (A B : ℝ)
    (hB : 0≤B)
    (hDiag : ∀ x,residualColumnGram C x x≤A)
    (hOff : ∀ x y,x≠y→ residualColumnGram C x y≤B) :
    ∑ u,(∑ x∈P,C u x)^2 ≤ (P.card:ℝ)*A+(P.card:ℝ)^2*B := by
  classical
  have hIdentity : (∑ u,(∑ x∈P,C u x)^2)=∑ x∈P,∑ y∈P,residualColumnGram C x y := by
    simp_rw [pow_two,sum_mul]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp_rw [mul_sum]
    rw [sum_comm]
    rfl
  rw [hIdentity]
  calc
    _ ≤ ∑ x∈P,∑ y∈P,((if x=y then A else 0)+B) := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      by_cases H : x=y
      · subst y
        simp only [ite_true]
        exact (hDiag x).trans (le_add_of_nonneg_right hB)
      · simpa only [H,ite_false,zero_add] using hOff x y H
    _ = _ := by
      have h (x : V) (hx : x∈P) : (∑ y∈P,((if x=y then A else 0)+B))=A+(P.card:ℝ)*B := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul]
        congr 1
        rw [sum_eq_single x]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp [hx]
      rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
      ring

omit [DecidableEq V] in
/-- For a nonnegative codegree column with bounded entries, one does
not need a fourth-power matrix estimate on the diagonal. -/
theorem residual_centered_gram_diagonal (c : V→V→ℝ) (x : V) (θ B S : ℝ)
    (hθ : 0≤θ) (hB : 0≤B) (hc : ∀ u,0≤c u x) (hBound : ∀ u,c u x≤B)
    (hSum : ∑ u,c u x≤S) :
    residualColumnGram (fun u v=>c u v-θ) x x ≤ B*S+(Fintype.card V:ℝ)*θ^2 := by
  classical
  unfold residualColumnGram
  calc
    _ ≤ ∑ u,(B*c u x+θ^2) := by
      apply sum_le_sum
      intro u _
      have h1 := mul_le_mul_of_nonneg_right (hBound u) (hc u)
      have h2 := mul_nonneg hθ (hc u)
      change (c u x-θ)*(c u x-θ)≤B*c u x+θ^2
      nlinarith only [h1,h2]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hSum hB) _

end
end JSP960.CriticalQuery.FixedSample

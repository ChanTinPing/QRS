module

public import Response.Regular.SubMean
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A B : Type*} {y : ℝ}

theorem cell_weight [DecidableEq A] [DecidableEq B]
    (S : Finset A) (T : Finset B) (hy : 0 ≤ y)
    (f : A → B → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    subMean S T y (fun I J => ∑ i ∈ I, ∑ j ∈ J, f i j) ≤
      subMass S T y * (y^2 * ∑ i ∈ S, ∑ j ∈ T, f i j) := by
  let g := fun i => ∑ j ∈ T, f i j
  have n (i) : 0 ≤ g i := Finset.sum_nonneg fun _ _ => hf i _
  let w := y*(1+y)^T.card
  have h (I : Finset A) :
      (∑ J ∈ T.powerset, y^(I.card+J.card)*(∑ i ∈ I, ∑ j ∈ J, f i j)) ≤
      w * (y^I.card * ∑ i ∈ I, g i) := by
    simp only [pow_add,mul_assoc,← Finset.mul_sum]
    rw [mul_left_comm w]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hy _)
    simp only [Finset.mul_sum (s := I)]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => weighted_incidences T hy (f i) (hf i)
  refine (Finset.sum_le_sum (s := S.powerset) (fun I _ => h I)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted_incidences S hy g n)
    (show 0 ≤ w by unfold w; positivity)).trans_eq ?_
  unfold w g subMass
  ring

theorem sum_sq_bound (S : Finset A) (f : A → ℝ) {q : ℝ} (h : (S.card:ℝ) ≤ q) :
    (∑ i ∈ S, |f i|)^2 ≤ q*(∑ i ∈ S, (f i)^2) := by
  have c := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |f i|)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq_abs] at c
  exact c.trans (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Response.Regular

module

public import Response.Regular.TensorLines
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem tensor_strip_sq (r μ : Option C → Option C → ℝ)
    (h : ∀ i, ∑ j, r i j = ∑ j, μ i j) {p q : ℝ} (hp : 0 ≤ p) (hl : p < 1)
    (hq : 0 ≤ q) (b : (q/(1-p)^2)^2 ≤ 2) (u v : Option C) :
    (∑ i, (∑ j, (kernel q p u i * kernel q p v j * r i j -
      kernel q p u i * kernel q p v j * μ i j))^2) ≤
      16 * (∑ i, ∑ j, (r i j-μ i j)^2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have z := signed_response_sq (f:=fun j => r i j-μ i j)
    (by rw [Finset.sum_sub_distrib,h,sub_self]) hq hp hl v
  have g := kernel_limit hq hp hl u i
  have a := mul_le_mul (pow_le_pow_left₀ g.1 g.2 2) z (sq_nonneg _) (sq_nonneg _)
  simp only [← mul_sub,mul_assoc,← Finset.mul_sum,mul_pow]
  refine a.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (q/(1-p)^2)])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def lineSquare (f : Labels C → ℝ) := ∑ i, (∑ j, f (i,j))^2
def colSquare (f : Labels C → ℝ) := ∑ j, (∑ i, f (i,j))^2
def tableSquare (f : Labels C → ℝ) := ∑ x, (f x)^2

theorem tensor_squares (r μ : Labels C → ℝ) (a : Labels C)
    (rows : ∀ i, ∑ j, r (i,j) = ∑ j, μ (i,j))
    (cols : ∀ j, ∑ i, r (i,j) = ∑ i, μ (i,j))
    {p q : ℝ} (hp : 0 ≤ p) (hl : p < 1)
    (hq : 0 ≤ q) (cap : (q/(1-p)^2)^2 ≤ 2) :
    let f := fun x => tensor q p a x * r x - tensor q p a x * μ x
    let D := ∑ x, (r x-μ x)^2
    lineSquare f ≤ 16*D ∧ colSquare f ≤ 16*D ∧ tableSquare f ≤ 4*D := by
  intro f D
  refine ⟨?_,?_,?_⟩
  · unfold lineSquare D
    rw [Fintype.sum_prod_type]
    exact tensor_strip_sq (fun i j => r (i,j)) (fun i j => μ (i,j)) rows hp hl hq cap a.1 a.2
  · unfold colSquare D
    rw [Fintype.sum_prod_type,Finset.sum_comm (f := fun i j => (r (i,j)-μ (i,j))^2)]
    simp only [f,tensor,mul_comm (kernel q p a.1 _)]
    exact tensor_strip_sq (fun i j => r (j,i)) (fun i j => μ (j,i)) cols hp hl hq cap a.2 a.1
  · unfold tableSquare f D
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_sub,mul_pow]
    have e := tensor_range hp hl hq a x
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [pow_le_pow_left₀ e.1 (e.2.1.trans cap) 2]) (sq_nonneg _)

end Response.Regular

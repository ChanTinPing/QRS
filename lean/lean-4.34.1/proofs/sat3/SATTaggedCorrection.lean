module

public import SATTaggedEnvelop
@[expose] public section

/-! The numerator polynomials of the inner score have disjoint
roles: P and K need a positive-part curvature bound; a negative
quadratic correction is free. -/
noncomputable section
namespace Response.SATSign.Tagged
open Set Finset

theorem bound_cell (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ nodeWeight n y ∧ nodeWeight n y ≤ 1 / ((n:ℝ)+1) := by
  have ht : 0 ≤ 1-y^2 := sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2)
  constructor
  · exact mul_nonneg (sq_nonneg y) (pow_nonneg ht n)
  · have h : (n:ℝ)*(1-(1-y^2))*(1-y^2)^(n-1) + (1-y^2)^n ≤ 1 := by
      have hh := three_cells n ⟨ht,sub_le_self _ (sq_nonneg y)⟩
      linarith only [hh,mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
        (Nat.cast_nonneg (α:=ℝ) (n-1))) (sq_nonneg (1-(1-y^2)))) (pow_nonneg ht (n-2))]
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht (sub_le_self _ (sq_nonneg y)) (Nat.sub_le n 1))
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg y))
    rw [le_div_iff₀ (by positivity)]
    unfold nodeWeight
    linarith only [h,hs,mul_nonneg ht (pow_nonneg ht n)]

theorem separable_chord
    (P K : ℝ → ℝ) (A B C : ℕ → ℝ) (N : ℕ)
    {x y z L a b H G : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hB : ∀ i ∈ range N, 0 ≤ B i) (hC : ∀ i ∈ range N, 0 ≤ C i) (hG : 0 ≤ G)
    (hL : z = a*x+b*L)
    (hp : a*P (1-x)+b*P (1-L)-P (1-z) ≤ a*b*(L-x)^2/2*H)
    (hk : a*K (1-x)+b*K (1-L)-K (1-z) ≤ a*b*(L-x)^2/2*G) :
    a*envelope P K A B C N x y + b*envelope P K A B C N L y -
      envelope P K A B C N z y ≤
    a*b*(L-x)^2/2 * (H+G*∑ i ∈ range N, B i/((i:ℝ)+2)) := by
  have he : a*(1-x)^2+b*(1-L)^2-(1-z)^2=a*b*(L-x)^2 := by
    rw [hL]
    linear_combination (1-(a*x^2+b*L^2))*hab
  unfold envelope
  rw [mul_add,mul_add,mul_add _ H,mul_sum,mul_sum,← mul_assoc _ G, mul_sum]
  rw [show ∀ p q r s t u : ℝ, p+q+(r+s)-(t+u)=p+r-t+(q+s-u) by intros; ring]
  apply add_le_add hp
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := bound_cell (i+1) hy
  have hb' := hB i hi
  have hc' := hC i hi
  have hK := mul_le_mul_of_nonneg_right hk (mul_nonneg hb' h.1)
  have hc := mul_nonneg
    (show 0 ≤ a*(1-x)^2+b*(1-L)^2-(1-z)^2 by rw [he];positivity) (mul_nonneg hc' h.1)
  have hA := congrArg (· * (A i * nodeWeight (i+1) y)) hab
  have hw : nodeWeight (i+1) y ≤ 1/((i:ℝ)+2) := by
    convert h.2 using 1
    push_cast
    ring
  have hh := mul_le_mul_of_nonneg_left hw (show 0 ≤ a*b*(L-x)^2/2*G*B i by positivity)
  simp only [div_eq_mul_inv] at hh hK ⊢
  linarith only [hA,hK,hc,hh]

#print axioms separable_chord
end Response.SATSign.Tagged

module

public import Response.Regular.CellGap
public import Response.Regular.Planted
@[expose] public section

noncomputable section
namespace Response.Regular

theorem near_one_kernel {k p q : ℝ} (hk : 10^15 ≤ k)
    (hp : 0 ≤ p) (small : k*p < 1) (eq : q = 1-k*p^2)
    (wild : k*((1-k*p)/q) ≤ 2) :
    1-1/10^9 ≤ q^2 ∧ (q/(1-p)^2)^2 ≤ 1+1/10^9 ∧
      (1-1/10^9)/k ≤ p*(1-p)/q := by
  have kp : 0 < k := by linarith
  have b : p ≤ 1/10^15 := by linarith only [small,mul_le_mul_of_nonneg_right hk hp]
  have l : 1-p ≤ q := by nlinarith only [mul_le_mul_of_nonneg_right small.le hp,eq]
  have h : q ≤ 1 := by linarith only [eq,mul_nonneg kp.le (sq_nonneg p)]
  have qp : 0 < q := by linarith
  have a : 0 < 1-p := by linarith
  have u : 1-1/10^9 ≤ q^2 := by nlinarith only [sq_nonneg (q-1),l,b]
  have c : (q/(1-p)^2)^2 ≤ 1+1/10^9 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    have m : q^2 ≤ 1 := by nlinarith
    have d : 1-4*p ≤ ((1-p)^2)^2 := by
      nlinarith only [sq_nonneg p,sq_nonneg ((1-p)^2-1)]
    linarith only [d,m,b]
  refine ⟨u,c,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ qp] at wild
  have w : 1-1/10^14 ≤ k*p := by
    by_contra! r
    linarith only [wild,h,mul_lt_mul_of_pos_left r kp,hk]
  rw [div_le_div_iff₀ kp qp]
  linarith only [h,w,mul_le_mul_of_nonneg_right small.le hp,b]

end Response.Regular

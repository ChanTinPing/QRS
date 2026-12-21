module

public import Response.Regular.TensorSquares
@[expose] public section

noncomputable section
namespace Response.Regular
variable {I : Type*} [Fintype I]

theorem mass_shift_sq {x P : I → ℝ} {D k : ℝ}
    (hk : (Fintype.card I:ℝ) ≤ 2*k) (n : ∑ i, P i = 1)
    (l : (∑ i, (x i-P i)^2) ≤ 16*D) :
    ((∑ i, x i)-1)^2 ≤ 32*k*D := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ))
    (fun i => x i-P i)
  simp only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at e
  rw [Finset.sum_sub_distrib,n] at e
  exact e.trans ((mul_le_mul hk l (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((Nat.cast_nonneg _).trans hk)).trans_eq (by ring))

theorem normalized_group_sq {x P w : I → ℝ} {D k α : ℝ}
    (hk : 0 < k) (n : ∑ i, P i = 1) (np : ∀ i, 0 ≤ P i)
    (cap : ∀ i, P i ≤ 4/k) (floor : 1/16 ≤ α)
    (shift : (α-1)^2 ≤ 32*k*D) (l : (∑ i, (x i-P i)^2) ≤ 16*D)
    (eq : ∀ i, α*w i = x i) :
    (∑ i, (w i-P i)^2) ≤ 73728*D := by
  have e (i : I) : (w i-P i)^2 ≤
      512*((x i-P i)^2 + 128*D * P i) := by
    have m : ((α-1)*P i)^2 ≤ 128*D*P i := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_right shift (sq_nonneg _)).trans ?_
      have d := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans shift)
        (show 0 < 32*k by positivity)
      have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mp (cap i)) (np i)
      linarith only [mul_le_mul_of_nonneg_left h d]
    have g : (α*(w i-P i))^2 ≤ 2*((x i-P i)^2 + ((α-1)*P i)^2) := by
      rw [mul_sub,eq]
      nlinarith only [sq_nonneg ((x i-P i)+(α-1)*P i)]
    rw [mul_pow] at g
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (show (0:ℝ) ≤ 1/16 by norm_num) floor 2) (sq_nonneg (w i-P i))
    linarith only [a,g,m]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,n,mul_one]
  linarith only [l]

end Response.Regular

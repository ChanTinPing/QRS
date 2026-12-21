module

public import Response.Regular.RowCosts
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] {k D z α β : ℝ}
variable {r μ e V W : Labels C → ℝ}

def slopeCost (z α β : ℝ) := 10000000000000 * ((α*z)^2 + β^2)

theorem derivative_price (c : RowCosts k D r μ e V W)
    (n : ∀ a, 0 ≤ μ a+r a) (hz : z^2*k = 1) (d : 0 ≤ D)
    (F : Labels C → ℝ)
    (der : ∀ a, |F a| ≤ α*z*V a + α*z^2*W a + β*e a) :
    (∑ a, (μ a+r a)*(F a)^2) ≤ slopeCost z α β * D := by
  have row (a) : (μ a+r a)*(F a)^2 ≤
      3*((α*z)^2*((μ a+r a)*V a^2) + (α*z^2)^2*((μ a+r a)*W a^2) +
          β^2*((μ a+r a)*e a^2)) := by
    have p := pow_le_pow_left₀ (abs_nonneg _) (der a) 2
    rw [sq_abs] at p
    have h (x y w : ℝ) : (x+y+w)^2 ≤ 3*(x^2+y^2+w^2) := by
      linarith only [sq_nonneg (x-y),sq_nonneg (y-w),sq_nonneg (w-x)]
    linarith only [mul_le_mul_of_nonneg_left (p.trans (h _ _ _)) (n a)]
  have total := Finset.sum_le_sum (s:=Finset.univ) fun a _ => row a
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  refine total.trans ?_
  have b := mul_le_mul_of_nonneg_left c.base (sq_nonneg (α*z))
  have m := mul_le_mul_of_nonneg_left c.masked (sq_nonneg (α*z^2))
  have a := mul_le_mul_of_nonneg_left c.energy (sq_nonneg β)
  have eq : (α*z^2)^2 * (2400000000000*k*D) = 2400000000000*(α*z)^2*D := by
    linarith only [congrArg (fun x => 2400000000000*α^2*z^2*D*x) hz]
  rw [eq] at m
  unfold slopeCost
  linarith only [a,b,m,mul_nonneg (sq_nonneg (α*z)) d,mul_nonneg (sq_nonneg β) d]

end Response.Regular

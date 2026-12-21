module

public import Response.Regular.ShiftedVariation
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def coordLine (c : Labels C → Option C) (i : Option C) :=
  Finset.univ.filter fun b => c b = i

theorem coord_lines (f : Labels C → ℝ) (i : Option C) :
    (∑ b ∈ coordLine Prod.fst i, f b) = ∑ j, f (i,j) ∧
    (∑ b ∈ coordLine Prod.snd i, f b) = ∑ j, f (j,i) := by
  simp only [coordLine,Finset.sum_filter,Fintype.sum_prod_type]
  constructor
  · rw [Finset.sum_comm]
    simp
  · simp

omit [DecidableEq C] in
theorem base_variation (r μ J : Labels C → ℝ)
    (hk : 1 ≤ (Fintype.card C:ℝ)) (cap : ∀ b, |J b| ≤ 2) :
    ∑ b, |J b*r b-J b*μ b| ≤
      4 * (Fintype.card C:ℝ) * √(∑ b, (r b-μ b)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Labels C => (1:ℝ))
    (fun b => |r b-μ b|)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sq_abs,
    Labels,Fintype.card_prod,Fintype.card_option,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  have g := sqrt_le_sqrt h
  rw [sqrt_sq_eq_abs,sqrt_mul (by positivity),← sq,sqrt_sq (by positivity)] at g
  have a (b) : |J b*r b-J b*μ b| ≤ 2*|r b-μ b| := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (cap b) (abs_nonneg _)
  refine (Finset.sum_le_sum fun b _ => a b).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans g) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)

theorem line_response (r μ : Option C → Option C → ℝ) (i : Option C)
    (h : ∑ j, r i j = ∑ j, μ i j) {p q : ℝ} (hp : 0 ≤ p) (hl : p < 1)
    (hq : 0 ≤ q) (b : (q/(1-p)^2)^2 ≤ 2) (u v : Option C) :
    |∑ j, (kernel q p u i * kernel q p v j * r i j -
      kernel q p u i * kernel q p v j * μ i j)| ≤
      4 * √(∑ l, ∑ j, (r l j-μ l j)^2) := by
  have z := signed_response_sq (f:=fun j => r i j-μ i j)
    (by rw [Finset.sum_sub_distrib,h,sub_self]) hq hp hl v
  have g := kernel_limit hq hp hl u i
  have a := mul_le_mul (pow_le_pow_left₀ g.1 g.2 2) z (sq_nonneg _) (sq_nonneg _)
  simp only [← mul_sub,mul_assoc,← Finset.mul_sum]
  have n : 0 ≤ ∑ l, ∑ j, (r l j-μ l j)^2 := by positivity
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt n]
  refine a.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (by nlinarith [sq_nonneg (q/(1-p)^2)])
    (Finset.single_le_sum (f:=fun l => ∑ j, (r l j-μ l j)^2) (fun _ _ => by positivity)
      (Finset.mem_univ i)) (by positivity) (by norm_num)

end Response.Regular

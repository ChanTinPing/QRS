module

public import Response.Regular.Entropy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype Ω] [Fintype B]

/-- Likelihood clipping without discarding the high-density part.
Used on the double-wildcard output when both centres are hard. -/
theorem density_cost {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hl : 2 ≤ L) :
    (x-y)^2 ≤ (2*x/L + 4*exp L*y) * cost x y := by
  have p : 0 < L := by linarith
  have e : 1 ≤ exp L := by linarith [add_one_le_exp L]
  have y' : y ≤ exp L*y := le_mul_of_one_le_left hy.le e
  by_cases h : x ≤ exp L*y
  · have b : (√x+√y)^2 ≤ 2*x/L + 4*exp L*y := by
      nlinarith [sq_sqrt hx, sq_sqrt hy.le,sq_nonneg (√x-√y),show 0 ≤ 2*x/L by positivity]
    calc
      _ = (√x+√y)^2 * (√x-√y)^2 := by
        rw [← mul_pow]; congr 1; nlinarith [sq_sqrt hx,sq_sqrt hy.le]
      _ ≤ _ := mul_le_mul b (hellinger hx hy) (sq_nonneg _) (by positivity)
  · have big := lt_of_not_ge h
    have lg : L ≤ log (x/y) := by
      rw [le_log_iff_exp_le (div_pos (hy.trans_le (y'.trans big.le)) hy)]
      exact (le_div_iff₀ hy).mpr big.le
    have b : L*x ≤ 2*cost x y := by
      unfold cost
      nlinarith [mul_le_mul_of_nonneg_left lg hx]
    calc
      _ ≤ x^2 := by nlinarith
      _ ≤ (2*x/L)*cost x y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ p]
        nlinarith [mul_le_mul_of_nonneg_left b hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_pos (exp_pos L) hy]) (cost_nonneg hx hy)

theorem local_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x-y)^2 ≤ (2*x+2*y)*cost x y := by
  have b : (√x+√y)^2 ≤ 2*x+2*y := by
    nlinarith [sq_sqrt hx, sq_sqrt hy.le,sq_nonneg (√x-√y)]
  calc
    _ = (√x+√y)^2 * (√x-√y)^2 := by
      rw [← mul_pow]; congr 1; nlinarith [sq_sqrt hx,sq_sqrt hy.le]
    _ ≤ _ := mul_le_mul b (hellinger hx hy) (sq_nonneg _) (by positivity)

theorem restricted_cs (U V W : Ω → ℝ) (hp : ∀ ω, 0 ≤ V ω) (hq : ∀ ω, 0 ≤ W ω)
    (hb : ∀ ω, U ω ^ 2 ≤ V ω * W ω) :
    (∑ ω, U ω)^2 ≤ (∑ ω, V ω)*(∑ ω, W ω) := by
  have bound (ω) : |U ω| ≤ √(V ω)*√(W ω) := by
    rw [← sqrt_mul (hp _),← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (hb _)
  have h := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun i _ => bound i)
  have r := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(V i)) (fun i => √(W i))
  simp only [sq_sqrt (hp _), sq_sqrt (hq _)] at r
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  exact hh.trans r

/-- Sparse test family bound. No independence is needed among the tests. -/
theorem sparse_test (p q : Ω → ℝ) (F W : B → Ω → ℝ) (s : Ω → Finset B)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hw : ∀ b x, 0 ≤ W b x) (dom : ∀ b x, (p x-q x)^2 ≤ W b x * cost (p x) (q x))
    (supp : ∀ b x, b ∉ s x → F b x = 0)
    {R : ℝ} (hr : 0 ≤ R) (bound : ∀ b, ∑ x, W b x * F b x ^ 2 ≤ R)
    {k : ℕ} (size : ∀ x, (s x).card ≤ k) :
    (∑ b, (∑ x, (p x-q x)*F b x)^2) ≤ R * (k * ∑ x, cost (p x) (q x)) := by
  classical
  let K := fun b x => if b ∈ s x then cost (p x) (q x) else 0
  have nn (b x) : 0 ≤ K b x := by unfold K; split; exact cost_nonneg (hp _) (hq _); exact le_rfl
  have each (b) : (∑ x, (p x-q x)*F b x)^2 ≤ R * ∑ x, K b x := by
    refine (restricted_cs _ (fun x => W b x * F b x ^ 2) (K b)
      (fun x => mul_nonneg (hw b x) (sq_nonneg _)) (nn b) ?_).trans
      (mul_le_mul_of_nonneg_right (bound b) (Finset.sum_nonneg fun i _ => nn b i))
    intro x
    unfold K
    split
    · rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_right (dom b x) (sq_nonneg (F b x))]
    · rename_i h
      simp [supp b x h]
  refine (Finset.sum_le_sum fun b _ => each b).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum (a:= (k:ℝ))]
  apply mul_le_mul_of_nonneg_left _ hr
  apply Finset.sum_le_sum
  intro x _
  unfold K
  simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size x) (cost_nonneg (hp _) (hq _))

end Response.Regular

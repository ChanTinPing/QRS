module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section

/-!
# Quantitative summation for first-repeat witnesses

A short repeat witness has at most three ordered pieces (stem and two
arms). A long-path witness has no extra edge but begins beyond a chosen
depth. This module proves the finite quantitative budget once their
individual timed/embedding bounds are supplied, including the logarithmic
time integral's algebraic conversion to powers, and the cost of completing
one or two marked book tips. It does not claim to prove the geometric
certificate or off-pattern conditional survival estimates.
-/

namespace JSP960.BookSingleSurvival.WitnessMass

open scoped BigOperators

noncomputable section

def coeff (x : ℝ) (j : Nat) : ℝ := x ^ j / (j.factorial : ℝ)

theorem coeff_nonneg {x : ℝ} (hx : 0 ≤ x) (j : Nat) : 0 ≤ coeff x j :=
  div_nonneg (pow_nonneg hx j) (by positivity)

theorem finite_coeff_le_exp (s : Finset Nat) {x : ℝ} (hx : 0 ≤ x) :
    (∑ j ∈ s, coeff x j) ≤ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact Summable.sum_le_tsum s (fun j _ => coeff_nonneg hx j)
    (Real.summable_pow_div_factorial x)

private theorem succ_le_two_pow (j : Nat) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

/-- Polynomial encoding overhead in the total ascent length may be paid
by replacing the clock/embedding parameter by a fixed multiple. -/
theorem polynomial_absorb (j r : Nat) :
    (j + 1 : ℝ) ^ r ≤ ((2 : ℝ) ^ r) ^ j := by
  have hbase : (j + 1 : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast succ_le_two_pow j
  simpa only [← pow_mul, Nat.mul_comm j r] using
    pow_le_pow_left₀ (by positivity : 0 ≤ (j + 1 : ℝ)) hbase r

/-- Three factorial denominators remain separate; replacing them by an
unweighted depth cutoff would miss this exponential bound. -/
theorem three_chain_sum_le_exp (s t u : Finset Nat)
    {x : ℝ} (hx : 0 ≤ x) (r : Nat) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u,
      (a + b + c + 1 : ℝ) ^ r * coeff x a * coeff x b * coeff x c)
      ≤ Real.exp (3 * ((2 : ℝ) ^ r * x)) := by
  let y := (2 : ℝ) ^ r * x
  have hy : 0 ≤ y := mul_nonneg (by positivity) hx
  have hpoint (a b c : Nat) :
      (a + b + c + 1 : ℝ) ^ r * coeff x a * coeff x b * coeff x c ≤
        coeff y a * coeff y b * coeff y c := by
    have hp : (a + b + c + 1 : ℝ) ^ r ≤ ((2 : ℝ) ^ r) ^ (a + b + c) := by
      simpa only [Nat.cast_add] using polynomial_absorb (a + b + c) r
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (coeff_nonneg hx a))
        (coeff_nonneg hx b)) (coeff_nonneg hx c)
    refine hm.trans_eq ?_
    simp only [coeff, y, pow_add, mul_pow]
    ring
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, coeff y a * coeff y b * coeff y c := by
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
        Finset.sum_le_sum (fun c _ => hpoint a b c)))
    _ = (∑ a ∈ s, coeff y a) * (∑ b ∈ t, coeff y b) * (∑ c ∈ u, coeff y c) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ Real.exp y * Real.exp y * Real.exp y := by
      exact mul_le_mul
        (mul_le_mul (finite_coeff_le_exp s hy) (finite_coeff_le_exp t hy)
          (Finset.sum_nonneg (fun j _ => coeff_nonneg hy j)) (Real.exp_nonneg _))
        (finite_coeff_le_exp u hy)
        (Finset.sum_nonneg (fun j _ => coeff_nonneg hy j))
        (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = Real.exp (3 * y) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- Long-path alternative: at depth at least L, the factorial series has
an explicit exponential tail, uniformly in the finite cutoff. -/
theorem long_path_series (s : Finset Nat) (L : Nat) {x : ℝ} (hx : 0 ≤ x) :
    (∑ j ∈ s.filter (fun j => L ≤ j), coeff x j) ≤
      Real.exp (2 * x) / (2 : ℝ) ^ L := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  apply (le_div_iff₀ hL).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ s.filter (fun j => L ≤ j), coeff (2 * x) j := by
      apply Finset.sum_le_sum
      intro j hj
      have hk := (Finset.mem_filter.mp hj).2
      have hpow : (2 : ℝ) ^ L ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hk
      calc
        coeff x j * (2 : ℝ) ^ L ≤ coeff x j * 2 ^ j :=
          mul_le_mul_of_nonneg_left hpow (coeff_nonneg hx j)
        _ = coeff (2 * x) j := by simp only [coeff, mul_pow]; ring
    _ ≤ Real.exp (2 * x) := finite_coeff_le_exp _ (by positivity)

/-- The precise dimensionless time integral used in the witness series:
mu_D is log(1+2D)/(2D). With a natural number of exponent units its
factorial sum is exactly a polynomial in 1+2D. -/
def timeBudget (D : ℝ) : ℝ := Real.log (1 + 2 * D) / (2 * D)

theorem time_budget_exp_pow (D : ℝ) (hD : 0 < D) (m : Nat) :
    Real.exp ((m : ℝ) * (2 * D * timeBudget D)) = (1 + 2 * D) ^ m := by
  have hd : (2 * D : ℝ) ≠ 0 := by positivity
  have h : 2 * D * timeBudget D = Real.log (1 + 2 * D) := by
    unfold timeBudget
    field_simp
  rw [h, Real.exp_natCast_mul, Real.exp_log (by positivity)]

/-- Summing the two types of charged witnesses while preserving the extra
initial edge factor: the long path has no extra edge, so its clock tail
must independently pay that lost factor. -/
theorem short_plus_long_budget
    (s t u v : Finset Nat) (L r : Nat) (x y p pref : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hpre : 0 ≤ pref)
    (tailPays : Real.exp (2 * y) / (2 : ℝ) ^ L ≤
      p * Real.exp (3 * ((2 : ℝ) ^ r * x)))
    (short long : ℝ)
    (hshort : short ≤ pref * p *
      (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u,
        (a + b + c + 1 : ℝ) ^ r * coeff x a * coeff x b * coeff x c))
    (hlong : long ≤ pref * (∑ j ∈ v.filter (fun j => L ≤ j), coeff y j)) :
    short + long ≤ 2 * pref * p * Real.exp (3 * ((2 : ℝ) ^ r * x)) := by
  have h₁ := hshort.trans (mul_le_mul_of_nonneg_left
    (three_chain_sum_le_exp s t u hx r) (mul_nonneg hpre hp))
  have h₂ := hlong.trans (mul_le_mul_of_nonneg_left
    ((long_path_series v L hy).trans tailPays) hpre)
  linarith only [h₁, h₂]

/-- Factorial loss for specifying m marked tips before finishing the k-tip
book. For the actual witness forest m = 1 or 2. -/
theorem factorial_completion_ratio (k m : Nat) (hm : m ≤ k) :
    (k.factorial : ℝ) / ((k - m).factorial : ℝ) ≤ (k : ℝ) ^ m := by
  have hf : (k.factorial : ℝ) =
      ((k - m).factorial : ℝ) * (k.descFactorial m : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hm).symm
  rw [hf, mul_comm, mul_div_cancel_right₀ _ (by positivity : ((k - m).factorial : ℝ) ≠ 0)]
  exact_mod_cast Nat.descFactorial_le_pow k m

/-- Annealed positive-witness count with m marked tips, after choosing the
other k-m tips from the two-anchor common neighborhood. The factor D^m
from the marked two-spoke incidences cancels exactly with the missing
D^m of the completion count. -/
theorem complete_marked_tips (n p D loss : ℝ)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hD : 0 ≤ D) (hloss : 0 ≤ loss)
    (hd : D = n * p ^ 2) (k m : Nat) (hm : m ≤ k) :
    (n ^ (m + 2) * p ^ (2 * m + 1) * loss) *
      (D ^ (k - m) / ((k - m).factorial : ℝ)) ≤
    (n ^ 2 * D ^ k / (k.factorial : ℝ)) * (p * loss * (k : ℝ) ^ m) := by
  have hcon : n ^ (m + 2) * p ^ (2 * m + 1) = n ^ 2 * p * D ^ m := by
    rw [hd, pow_add n, pow_add p, pow_mul p, mul_pow, pow_one]
    ring
  have hpow : D ^ m * D ^ (k - m) = D ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have heq : (n ^ (m + 2) * p ^ (2 * m + 1) * loss) *
      (D ^ (k - m) / ((k - m).factorial : ℝ)) =
    (n ^ 2 * D ^ k / (k.factorial : ℝ)) *
      (p * loss * ((k.factorial : ℝ) / ((k - m).factorial : ℝ))) := by
    rw [hcon, ← hpow]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (factorial_completion_ratio k m hm) (mul_nonneg hp hloss))
    (div_nonneg (mul_nonneg (pow_nonneg hn _) (pow_nonneg hD _)) (by positivity))

end

end JSP960.BookSingleSurvival.WitnessMass

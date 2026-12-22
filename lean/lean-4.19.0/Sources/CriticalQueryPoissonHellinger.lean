module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
@[expose] public section

/-!
# Poisson Hellinger costs for sparse marks

The analytic identity handles zero-rate bins exactly. For unmarked counts,
when the two means have a common positive lower bound, the precise cost is
quadratic in their discrepancy. No division by a marked rate is needed.
-/
namespace JSP960.CriticalQuery.Poisson
open Real
noncomputable section

def mass (a : ℝ) (n : ℕ) : ℝ :=
  exp (-a) * a ^ n / (n.factorial : ℝ)

theorem mass_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ mass a n := by
  unfold mass
  positivity

theorem hasSum_mass (a : ℝ) : HasSum (mass a) 1 := by
  have h : HasSum (fun n : ℕ => a ^ n / (n.factorial : ℝ)) (exp a) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  have he := h.mul_left (exp (-a))
  rw [← exp_add, neg_add_cancel, exp_zero] at he
  have hEq : (fun n : ℕ => exp (-a) * (a^n / (n.factorial : ℝ))) = mass a := by
    funext n
    exact (mul_div_assoc _ _ _).symm
  rwa [hEq] at he

theorem sqrt_mass {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    √(mass a n) = exp (-a/2) * (√a)^n / √(n.factorial : ℝ) := by
  have hex : √(exp (-a)) = exp (-a/2) := by
    rw [← sqrt_sq (exp_pos (-a/2)).le, ← exp_natCast_mul]
    congr 2
    ring
  have hpow (m : ℕ) : √(a ^ m) = (√a)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, sqrt_mul (pow_nonneg ha _), ih, pow_succ]
  rw [mass, sqrt_div (by positivity), sqrt_mul (by positivity), hex, hpow]

/-- The termwise Hellinger affinity is a rescaled Poisson law at geometric
mean rate. Both zero-degenerate Poisson laws are included. -/
theorem affinity_summand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    √(mass a n) * √(mass b n) =
      exp (-(√a-√b)^2/2) * mass (√a * √b) n := by
  rw [sqrt_mass ha n, sqrt_mass hb n, mass]
  have hF : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hE : exp (-a/2) * exp (-b/2) =
      exp (-(√a-√b)^2/2) * exp (-(√a*√b)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    nlinarith [sq_sqrt ha,sq_sqrt hb]
  rw [mul_pow, div_mul_div_comm, ← sq, sq_sqrt hF.le, mul_mul_mul_comm, hE]
  ring

theorem affinity_hasSum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasSum (fun n => √(mass a n) * √(mass b n)) (exp (-(√a-√b)^2/2)) := by
  have h := (hasSum_mass (√a * √b)).mul_left (exp (-(√a-√b)^2/2))
  rw [mul_one] at h
  have hEq : (fun n => exp (-(√a-√b)^2/2) * mass (√a * √b) n) =
      (fun n => √(mass a n) * √(mass b n)) := by
    funext n
    exact (affinity_summand ha hb n).symm
  rwa [hEq] at h

/-- Actual infinite sum of squared square-root differences. -/
theorem hsq_hasSum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasSum (fun n => (√(mass a n) - √(mass b n))^2)
      (2 - 2 * exp (-(√a-√b)^2/2)) := by
  have h := ((hasSum_mass a).add (hasSum_mass b)).sub ((affinity_hasSum ha hb).mul_left 2)
  norm_num at h
  have hEq : (fun n => mass a n + mass b n - 2*(√(mass a n)*√(mass b n))) =
      (fun n => (√(mass a n) - √(mass b n))^2) := by
    funext n
    rw [sub_sq, sq_sqrt (mass_nonneg ha n), sq_sqrt (mass_nonneg hb n)]
    ring
  rwa [hEq] at h

def cost (a b : ℝ) : ℝ := 2 - 2 * exp (-(√a-√b)^2/2)

theorem cost_le_rootSquare (a b : ℝ) : cost a b ≤ (√a-√b)^2 := by
  have h := add_one_le_exp (-(√a-√b)^2/2)
  unfold cost
  linarith

theorem cost_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cost a b ≤ |a-b| := by
  apply (cost_le_rootSquare a b).trans
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hs := sqrt_le_sqrt h
    nlinarith [sq_sqrt ha,sq_sqrt hb, mul_nonneg (sqrt_nonneg a) (sub_nonneg.mpr hs)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hs := sqrt_le_sqrt h
    nlinarith [sq_sqrt ha,sq_sqrt hb, mul_nonneg (sqrt_nonneg b) (sub_nonneg.mpr hs)]

theorem cost_le_quadratic {a b h : ℝ} (h0 : 0 < h) (ha : h ≤ a) (hb : h ≤ b) :
    cost a b ≤ (a-b)^2 / (4*h) := by
  apply (cost_le_rootSquare a b).trans
  have hp := sqrt_le_sqrt ha
  have hq := sqrt_le_sqrt hb
  have hs : 4*h ≤ (√a+√b)^2 := by
    nlinarith [sq_sqrt h0.le, sq_nonneg (√a + √b - 2*√h),
      mul_nonneg (sqrt_nonneg h) (show 0 ≤ √a+√b-2*√h by linarith)]
  apply (le_div_iff₀ (by positivity)).mpr
  have hEq : (√a-√b)^2*(√a+√b)^2 = (a-b)^2 := by
    rw [← mul_pow]
    congr 1
    nlinarith [sq_sqrt (h0.le.trans ha),sq_sqrt (h0.le.trans hb)]
  rw [← hEq]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

#print axioms affinity_hasSum
#print axioms hsq_hasSum
#print axioms cost_le_abs
#print axioms cost_le_quadratic
end
end JSP960.CriticalQuery.Poisson


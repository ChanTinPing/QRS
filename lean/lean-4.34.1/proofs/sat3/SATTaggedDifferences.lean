module

public import Response.SATSign.FaceHighBlueMark
@[expose] public section

/-!
# Positive formula for tagged warning moments

For a sequence M define T(q,n)=(1-q shift)^n. We only use this recursive
identity, avoiding any signed numerical evaluation of high-order moments.
-/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set
open Response.SAT
open Response.ER (UnitInterval Law)

def diff (q : ℝ) (M : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => M k
  | n+1, k => diff q M n k - q * diff q M n (k+1)

theorem diff_comm (q : ℝ) (M : ℕ → ℝ) (n j k : ℕ) :
    diff q (diff 1 M j) (n+1) k =
      (1-q)*diff q (diff 1 M j) n k + q*diff q (diff 1 M (j+1)) n k := by
  induction n generalizing k with
  | zero => simp only [diff]; ring
  | succ n ih =>
    have he (l : ℕ) : diff q (diff 1 M l) (n+1) k =
        diff q (diff 1 M l) n k - q * diff q (diff 1 M l) n (k+1) := rfl
    conv_lhs => rw [diff, ih k, ih (k+1)]
    conv_rhs => rw [he j,he (j+1)]
    ring

theorem diff_positive {q u : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (M : ℕ → ℝ)
    (hm : ∀ j, diff 1 M 1 0 * u^j ≤ diff 1 M (j+1) 0) (n j : ℕ) :
    diff 1 M 1 0 * u^j * (1-q+q*u)^n ≤ diff q (diff 1 M (j+1)) n 0 := by
  induction n generalizing j with
  | zero => simpa only [pow_zero, mul_one, diff] using hm j
  | succ n ih =>
    rw [diff_comm q M n (j+1),pow_succ]
    have h1 := mul_le_mul_of_nonneg_left (ih j) (sub_nonneg.2 hq.2)
    have h2 := mul_le_mul_of_nonneg_left (ih (j+1)) hq.1
    rw [pow_succ u] at h2
    linarith only [h1,h2]

theorem diff_tagged {q u : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hu : 0 < u) (M : ℕ → ℝ)
    (hm : ∀ j, diff 1 M 1 0 * u^j ≤ diff 1 M (j+1) 0) (n : ℕ) :
    M 0 * (1-q)^n + diff 1 M 1 0 / u * ((1-q+q*u)^n-(1-q)^n) ≤ diff q M n 0 := by
  induction n with
  | zero => simp [diff]
  | succ n ih =>
    change _ ≤ diff q (diff 1 M 0) (n+1) 0
    rw [diff_comm q M n 0,pow_succ (1-q),pow_succ (1-q+q*u)]
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hq.2)
    have h2 := mul_le_mul_of_nonneg_left (diff_positive (u:=u) hq M hm n 0) hq.1
    rw [pow_zero,mul_one] at h2
    change _ ≤ (1-q)*diff q M n 0 + q*diff q (diff 1 M 1) n 0
    refine le_trans ?_ (add_le_add h1 h2)
    apply le_of_eq
    field_simp
    ring

theorem diff_cont (M : ℕ → ℝ) (n k : ℕ) : Continuous (fun q => diff q M n k) := by
  induction n generalizing k with
  | zero => exact continuous_const
  | succ n ih => exact (ih k).sub (continuous_id.mul (ih (k+1)))

theorem diff_lift {I : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (h1 : u * diff 1 I 1 0 ≤ diff 1 I 2 0)
    (h : ∀ n : ℕ, u^n*(diff 1 I 2 0-u*diff 1 I 1 0) ≤
       diff 1 I (n+2) 0-u*diff 1 I (n+1) 0) (j : ℕ) :
    diff 1 I 1 0 * u^j ≤ diff 1 I (j+1) 0 := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp := (mul_nonneg (pow_nonneg hu n) (sub_nonneg.2 h1)).trans (h n)
    linarith only [hp,mul_le_mul_of_nonneg_right ih hu]

theorem scalar_tag {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) (n : ℕ) :
    u^n*(z^2-u*z) ≤ z^(n+2)-u*z^(n+1) := by
  have h : 0 ≤ (z^n-u^n)*(z-u) := by
    rcases le_total u z with h|h
    · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hu h n)) (sub_nonneg.2 h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hz h n)) (sub_nonpos.2 h)
  rw [pow_add z n 2, pow_succ z n]
  linarith only [mul_nonneg hz h]

#print axioms diff_tagged
#print axioms diff_lift
end Response.SATSign.Tagged

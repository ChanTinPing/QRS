module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

noncomputable section
namespace Response.Cube

/-- A finite experiment with n trials left, k activations so far and
probability z of ending without success. A history may be refined by
any finite mixture before the next trial. A successful trial contributes
zero to failure. Active failures consume one unit of the budget. -/
inductive Experiment (p q : ℝ) (N : ℕ) : ℕ → ℕ → ℝ → Prop where
  | success (n k) : Experiment p q N n k 0
  | done (k) : Experiment p q N 0 k 1
  | over (n k) (h : N < k) : Experiment p q N n k 1
  | mix {n k x y} (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
      (hx : Experiment p q N n k x) (hy : Experiment p q N n k y) :
      Experiment p q N n k (w*x + (1-w)*y)
  | trial {n k x y} (a s : ℝ) (hs : p ≤ s) (ha : s ≤ a) (hq : a ≤ q)
      (hx : Experiment p q N n k x) (hy : Experiment p q N n (k+1) y) :
      Experiment p q N (n+1) k ((1-a)*x + (a-s)*y)

private theorem trial_bound {a s p q u v x y : ℝ}
    (hs : p ≤ s) (ha : s ≤ a) (hq : a ≤ q) (hp : 0 ≤ p)
    (hq' : q ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x ≤ u + v) (hy : y ≤ u + 2*v) :
    (1-a)*x + (a-s)*y ≤ u*(1-p) + v*(1+q) := by
  calc
    _ ≤ (1-a)*(u+v) + (a-s)*(u+2*v) :=
      add_le_add (mul_le_mul_of_nonneg_left hx (by linarith))
        (mul_le_mul_of_nonneg_left hy (by linarith))
    _ = u*(1-s) + v*(1+a-2*s) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hu)
      (mul_le_mul_of_nonneg_left (by linarith) hv)

/-- The two terms pay respectively for survival and for overflow.
This induction never conditions on future non-overflow. -/
theorem stopped_bound {n k N : ℕ} {p q z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (h : Experiment p q N n k z) :
    z ≤ (1-p)^n + 2^k / (2:ℝ)^N * (1+q)^n := by
  have h1 : 0 ≤ 1-p := by linarith
  induction h with
  | success n k => positivity
  | done k =>
    simp only [pow_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | over n k hk =>
    apply le_add_of_nonneg_of_le (by positivity)
    have hk' : (1:ℝ) ≤ 2^k / (2:ℝ)^N :=
      (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hk.le)
    exact one_le_mul_of_one_le_of_one_le hk' (one_le_pow₀ (by linarith))
  | mix w hw hw' _ _ ix iy =>
    nlinarith [mul_le_mul_of_nonneg_left ix hw,
      mul_le_mul_of_nonneg_left iy (sub_nonneg.mpr hw')]
  | @trial n k x y a s hs ha hqa _ _ ix iy =>
    rw [pow_succ, pow_succ (1+q), ← mul_assoc]
    apply trial_bound hs ha hqa hp hq' (by positivity) (by positivity) ix
    rw [pow_succ] at iy
    exact iy.trans_eq (by ring)

theorem failure_bound {L N : ℕ} {p q z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (h : Experiment p q N L 0 z) :
    z ≤ (1-p)^L + (1+q)^L / 2^N := by
  simpa [div_eq_mul_inv, mul_comm] using stopped_bound hp hp' hq hq' h

theorem exponential_bound {L N : ℕ} {p q z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hN : 2 * (L:ℝ) * q ≤ N)
    (h : Experiment p q N L 0 z) :
    z ≤ Real.exp (-(L:ℝ)*p) + Real.exp (-(2*Real.log 2-1)*L*q) := by
  apply (failure_bound hp hp' hq hq' h).trans
  apply add_le_add
  · rw [neg_mul, ← mul_neg, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
  · calc
      _ ≤ Real.exp ((L:ℝ)*q) / Real.exp ((N:ℝ) * Real.log 2) := by
        rw [Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) _) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_sub, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right hN (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end Response.Cube

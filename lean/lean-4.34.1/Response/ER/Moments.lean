module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Closing the self-referential second moment estimate of ER III. -/
noncomputable section
open Finset Real Filter
namespace Response.ER

variable {Ω : Type} [Fintype Ω]

def mean (w z : Ω → ℝ) := ∑ i, w i * z i
def second (w z : Ω → ℝ) := ∑ i, w i * z i ^ 2
def success (w z : Ω → ℝ) := ∑ i, if z i = 0 then 0 else w i

theorem support_bound (w z : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) :
    mean w z ^ 2 ≤ success w z * second w z := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => if z i = 0 then (0 : ℝ) else √(w i)) (fun i => √(w i) * z i)
  have eq₁ (i : Ω) : (if z i = 0 then 0 else √(w i)) * (√(w i) * z i) = w i * z i := by
    split
    · simp_all
    · rw [← mul_assoc, ← sq, sq_sqrt (hw i)]
  have eq₂ (i : Ω) : (if z i = 0 then 0 else √(w i)) ^ 2 =
      if z i = 0 then 0 else w i := by
    split <;> simp [sq_sqrt (hw i)]
  have eq₃ (i : Ω) : (√(w i) * z i) ^ 2 = w i * z i ^ 2 := by
    rw [mul_pow, sq_sqrt (hw i)]
  simp only [eq₁,eq₂,eq₃] at h
  exact h

/-- No lower bound on any individual history mass is required. -/
theorem absorb {M a b : ℝ} (hm : 0 ≤ M) (hb : b ≤ a)
    (h : M ≤ a^2 + b * √M) : M ≤ (2*a)^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hb (sqrt_nonneg M)
  nlinarith [sq_sqrt hm, sq_nonneg (√M - a)]

theorem pruned_bound (w z : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    {s r : ℝ} (hs : 0 ≤ s)
    (first : exp (s-r) ≤ mean w z)
    (pair : second w z ≤ exp (s+r)^2 + exp r * √(second w z)) :
    exp (-(4*r)) / 4 ≤ success w z := by
  have hm : 0 ≤ second w z :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hp : 0 ≤ success w z := by
    apply sum_nonneg
    intro i _
    split <;> simp [hw i]
  have h := absorb hm (exp_le_exp.mpr (by linarith : r ≤ s+r)) pair
  have hx : exp (s-r)^2 ≤ success w z * (2 * exp (s+r))^2 :=
    (pow_le_pow_left₀ (exp_pos _).le first 2).trans
      ((support_bound w z hw).trans (mul_le_mul_of_nonneg_left h hp))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*exp (s+r))^2)
  refine le_trans (le_of_eq ?_) hx
  rw [mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
  calc
    _ = exp (-(4*r)) * exp (2*(s+r)) := by norm_num; ring
    _ = _ := by rw [← exp_add]; congr 1; push_cast; ring

/-- Subexponential probability on arbitrary finite spaces, with an explicit slack. -/
theorem subexponential {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (w z : (n : ℕ) → Ω n → ℝ) (hw : ∀ n i, 0 ≤ w n i)
    {S : ℝ} (hS : 0 ≤ S)
    (rate : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      exp (n*S - n*δ) ≤ mean (w n) (z n) ∧
      second (w n) (z n) ≤ exp (n*S + n*δ)^2 + exp (n*δ) * √(second (w n) (z n))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, exp (-(n*ε)) ≤ success (w n) (z n) := by
  intro ε hε
  have h : ∀ᶠ n : ℕ in atTop, log 4 / (ε / 2) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [rate (ε/8) (by positivity), h] with n hn h₄
  apply le_trans _ (pruned_bound (w n) (z n) (hw n) (mul_nonneg (Nat.cast_nonneg n) hS) hn.1 hn.2)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have ht := (div_le_iff₀ (by positivity : 0 < ε/2)).mp h₄
  calc
    _ = exp (-(n*ε) + log 4) := by rw [exp_add,exp_log (by norm_num)]
    _ ≤ _ := exp_le_exp.mpr (by linarith)
end Response.ER


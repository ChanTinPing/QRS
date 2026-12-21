module

public import Response.SATSign.FaceHighTaylor
@[expose] public section

/-! Scale the Taylor polynomial before checking any of the 73 price
windows. The integer inputs may use twice the fixed grid denominator
for a midpoint; no claim about a floating-point implementation. -/
namespace Response.SATSign.Tagged.Packing
open Finset Real

def num (x m : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => (num x m k + (-(x:ℤ))^k)*(k+1:ℤ)*m

def denom (n m : ℕ) : ℕ := n.factorial*m^n

theorem num_cast (x m n : ℕ) (hm : 0 < m) :
    (num x m n:ℝ) = (denom n m:ℝ) * priceExpCenter n (-(x:ℝ)/m) := by
  induction n with
  | zero => simp [num,priceExpCenter]
  | succ k ih =>
    rw [num,Int.cast_mul,Int.cast_mul,Int.cast_add,ih]
    unfold denom priceExpCenter
    rw [sum_range_succ,Nat.factorial_succ]
    push_cast
    have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
    rw [pow_succ,div_pow]
    field_simp

def den (x m : ℕ) := (denom x m : ℤ)*x
def lower (x m n : ℕ) := num x m n*n - (n+1:ℤ)*(x:ℤ)^n
def upper (x m n : ℕ) := num x m n*n + (n+1:ℤ)*(x:ℤ)^n

theorem den_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : 0 < (den n m:ℝ) := by
  unfold den denom
  push_cast
  exact mul_pos (mul_pos (by exact_mod_cast n.factorial_pos) (by positivity)) (by positivity)

theorem exp_price {x m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hx : x ≤ m) :
    (lower x m n:ℝ) ≤ (den n m:ℝ)*exp (-(x:ℝ)/m) ∧
    (den n m:ℝ)*exp (-(x:ℝ)/m) ≤ (upper x m n:ℝ) := by
  have hq : |-(x:ℝ)/m| = (x:ℝ)/m := by rw [neg_div,abs_neg,abs_of_nonneg (by positivity)]
  have ha : |-(x:ℝ)/m| ≤ 1 := by
    rw [hq]
    exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hx)
  obtain ⟨hl,hu⟩ := priceExp_bounds ha hn
  have he : (den n m:ℝ)*priceExpError n (-(x:ℝ)/m) = ((n:ℝ)+1)*(x:ℝ)^n := by
    unfold den denom priceExpError
    rw [hq,div_pow]
    push_cast
    have hf : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    field_simp
  have hs : (den n m:ℝ)*priceExpCenter n (-(x:ℝ)/m) = (num x m n:ℝ)*n := by
    rw [num_cast x m n hm,den,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    ring
  have hl' := mul_le_mul_of_nonneg_left hl (den_pos hm hn).le
  have hu' := mul_le_mul_of_nonneg_left hu (den_pos hm hn).le
  rw [mul_sub,hs,he] at hl'
  rw [mul_add,hs,he] at hu'
  unfold lower upper
  push_cast
  exact ⟨hl',hu'⟩

#print axioms exp_price
end Response.SATSign.Tagged.Packing
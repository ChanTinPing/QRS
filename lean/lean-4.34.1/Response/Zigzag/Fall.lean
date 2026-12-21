module

public import Response.Zigzag.Factor
@[expose] public section
open Real
namespace Response.Zigzag
theorem fall (n k b : ℕ) (hk : k ≤ n) :
    n^b * k.descFactorial b ≤ k^b * n.descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : n*(k-b) ≤ k*(n-b) := by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm k n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right b hk) _
    rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
    have hu := Nat.mul_le_mul ih h
    ring_nf at hu ⊢
    exact hu

theorem choose_ratio (n k b : ℕ) (hk : k ≤ n) :
    n^b * k.choose b ≤ k^b * n.choose b := by
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos b)
  have h := fall n k b hk
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at h
  linarith

theorem choose_drop {n : ℕ} (hn : 0 < n) (r b : ℕ) (hb : 0 < b) :
    ((n-r).choose b:ℝ) ≤ n.choose b * exp (-((r:ℝ)*b/n)) := by
  rcases le_total r n with he|he
  · have hh : (n:ℝ)^b * ((n-r).choose b:ℝ) ≤ ((n-r:ℕ):ℝ)^b * (n.choose b:ℝ) :=
      by exact_mod_cast choose_ratio n (n-r) b (Nat.sub_le n r)
    rw [Nat.cast_sub he,mul_comm ((n:ℝ)^b)] at hh
    have h1 : ((n-r).choose b:ℝ) ≤ n.choose b * (((n:ℝ)-r)/n)^b := by
      rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (n.choose b:ℝ)]
      exact hh
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show -((r:ℝ)*b/n) = b * (-((r:ℝ)/n)) by ring,exp_natCast_mul]
    apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast he)) (by positivity))
    rw [sub_div,div_self (by positivity)]
    linarith [add_one_le_exp (-((r:ℝ)/n))]
  rw [Nat.sub_eq_zero_of_le he,Nat.choose_eq_zero_of_lt hb,Nat.cast_zero]
  positivity
end Response.Zigzag

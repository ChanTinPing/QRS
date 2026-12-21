module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! An inverse square root series derived from one finite convolution,
without importing a generalized real binomial theorem. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Finset Real

def halfCoeff : ℕ → ℝ
  | 0 => 1
  | n+1 => halfCoeff n * ((2*(n:ℝ)+1)/(2*((n:ℝ)+1)))

theorem halfCoeff_mem (n : ℕ) : halfCoeff n ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => simp [halfCoeff]
  | succ n ih =>
    have hp : 0 < 2*((n:ℝ)+1) := by positivity
    have h₁ : 0 ≤ (2*(n:ℝ)+1)/(2*((n:ℝ)+1)) := by positivity
    have h₂ : (2*(n:ℝ)+1)/(2*((n:ℝ)+1)) ≤ 1 := by
      apply (div_le_one hp).2
      linarith only
    exact ⟨mul_nonneg ih.1 h₁,(mul_le_mul_of_nonneg_left h₂ ih.1).trans (by simpa only [mul_one] using ih.2)⟩

theorem halfCoeff_step (n : ℕ) :
    2*((n:ℝ)+1)*halfCoeff (n+1) = (2*(n:ℝ)+1)*halfCoeff n := by
  rw [halfCoeff]
  have hp : (2*((n:ℝ)+1)) ≠ 0 := by positivity
  field_simp

def halfConv (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal n, halfCoeff p.1*halfCoeff p.2

theorem halfConv_succ (n : ℕ) : halfConv (n+1) = halfConv n := by
  have ht : 0 < (n:ℝ)+1 := by positivity
  apply (mul_left_cancel₀ ht.ne')
  have hswap (k : ℕ) :
      (∑ p ∈ Finset.antidiagonal k, (p.2:ℝ)*(halfCoeff p.1*halfCoeff p.2)) =
      (∑ p ∈ Finset.antidiagonal k, (p.1:ℝ)*(halfCoeff p.1*halfCoeff p.2)) := by
    calc
      _ = ∑ p ∈ Finset.antidiagonal k, (p.2:ℝ)*(halfCoeff p.2*halfCoeff p.1) := by
        apply sum_congr rfl
        intro p _
        ring
      _ = _ := Finset.Nat.sum_antidiagonal_swap
        (f := fun p => (p.1:ℝ)*(halfCoeff p.1*halfCoeff p.2))
  have hweighted (k : ℕ) : (k:ℝ)*halfConv k =
      2*(∑ p ∈ Finset.antidiagonal k, (p.1:ℝ)*(halfCoeff p.1*halfCoeff p.2)) := by
    unfold halfConv
    calc
      _ = ∑ p ∈ Finset.antidiagonal k, ((p.1:ℝ)*(halfCoeff p.1*halfCoeff p.2) +
          (p.2:ℝ)*(halfCoeff p.1*halfCoeff p.2)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        have hh : (p.1:ℝ)+(p.2:ℝ) = k := by
          exact_mod_cast (Finset.mem_antidiagonal.mp hp)
        linear_combination -(halfCoeff p.1*halfCoeff p.2)*hh
      _ = _ := by rw [sum_add_distrib,hswap k,two_mul]
  have hh : (2:ℝ)*(∑ p ∈ Finset.antidiagonal (n+1),
        (p.1:ℝ)*(halfCoeff p.1*halfCoeff p.2)) =
      2*(∑ p ∈ Finset.antidiagonal n, (p.1:ℝ)*(halfCoeff p.1*halfCoeff p.2)) +
        halfConv n := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero,zero_mul,zero_add]
    unfold halfConv
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have hstep := halfCoeff_step p.1
    change 2*(((p.1+1:ℕ):ℝ)*(halfCoeff (p.1+1)*halfCoeff p.2)) =
      2*((p.1:ℝ)*(halfCoeff p.1*halfCoeff p.2))+halfCoeff p.1*halfCoeff p.2
    rw [Nat.cast_succ]
    linear_combination halfCoeff p.2*hstep
  have ht := hweighted (n+1)
  rw [hh, ← hweighted n, Nat.cast_succ] at ht
  linarith only [ht]

theorem halfConv_one (n : ℕ) : halfConv n = 1 := by
  induction n with
  | zero => simp [halfConv,halfCoeff]
  | succ n ih => rw [halfConv_succ,ih]

theorem inverse_root_series {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    HasSum (fun n : ℕ => halfCoeff n*z^n) (√(1-z))⁻¹ := by
  let f := fun n : ℕ => halfCoeff n*z^n
  have hzn : ‖z‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hz.1] using hz.2
  have hnorm : Summable fun n => ‖f n‖ := by
    apply Summable.of_nonneg_of_le _ _ (hasSum_geometric_of_norm_lt_one hzn).summable
    · intro n
      positivity
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (halfCoeff_mem n).1 (pow_nonneg hz.1 n))]
    exact mul_le_of_le_one_left (pow_nonneg hz.1 n) (halfCoeff_mem n).2
  have hC (n : ℕ) : (∑ p ∈ Finset.antidiagonal n, f p.1*f p.2) = z^n := by
    have h := halfConv_one n
    change (∑ p ∈ Finset.antidiagonal n, halfCoeff p.1*halfCoeff p.2) = 1 at h
    rw [← one_mul (z^n),← h,sum_mul]
    apply sum_congr rfl
    intro p hp
    have he := Finset.mem_antidiagonal.mp hp
    unfold f
    rw [← he,pow_add]
    ring
  have hsq : (∑' n, f n)^2 = (1-z)⁻¹ := by
    rw [pow_two,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
    simp_rw [hC]
    exact tsum_geometric_of_norm_lt_one hzn
  have hpos : 0 ≤ ∑' n, f n := tsum_nonneg fun n =>
    mul_nonneg (halfCoeff_mem n).1 (pow_nonneg hz.1 n)
  have hs : 0 < 1-z := sub_pos.mpr hz.2
  have hRt : ((√(1-z))⁻¹)^2 = (1-z)⁻¹ := by rw [inv_pow,sq_sqrt hs.le]
  have he : (∑' n, f n) = (√(1-z))⁻¹ := by
    exact (sq_eq_sq₀ hpos (inv_nonneg.mpr (sqrt_nonneg (1-z)))).mp (hsq.trans hRt.symm)
  rw [← he]
  exact hnorm.of_norm.hasSum

#print axioms halfConv_one
#print axioms inverse_root_series
end Response.SATSign.DotMoment

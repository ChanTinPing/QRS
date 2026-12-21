module

public import TrueFourCycleGeometricRawTail
@[expose] public section

/-! Retain the denominator saving in the raw four-cycle cutoff.
A merely geometric-in-depth bound is not enough when removing the
cutoff on the effective side, because all proposed short core
catalogues are still enumerated. -/
namespace JSP960.TrueFourCycle

theorem raw_factorial_ratio_bound {B : ℝ} (hB : 0 ≤ B) {d : ℕ} (hd : 0 < d) :
    B^d / (d.factorial:ℝ) ≤ (3*B/(d:ℝ))^d := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (x:=(1:ℝ)) (n:=3) (by norm_num) le_rfl (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
    linarith
  calc
    _ = ((d:ℝ)^d/(d.factorial:ℝ))*(B/(d:ℝ))^d := by
      rw [div_pow]
      field_simp
      ring
    _ ≤ Real.exp (d:ℝ)*(B/(d:ℝ))^d :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ hdR.le _) (by positivity)
    _ = (Real.exp 1 * (B/(d:ℝ)))^d := by
      rw [mul_pow,← Real.exp_nat_mul,mul_one]
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ B/(d:ℝ))) _

theorem raw_tail_pays_effective_multiplicity
    {n B β γ A P : ℝ} {d K : ℕ} (hn : 1 ≤ n) (hB : 0 ≤ B) (hd : 0 < d)
    (hRaw : 3*B*n^γ ≤ (d:ℝ))
    (hBalance : (A+P) ≤ (γ-(K:ℝ)*β)*(d:ℝ)) :
    n^P * (n^β)^(K*d) * (B^d/(d.factorial:ℝ)) ≤ n^(-A) := by
  have hn0 : 0 < n := by linarith
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hRadius : 3*B/(d:ℝ) ≤ n^(-γ) := by
    rw [Real.rpow_neg hn0.le]
    apply (div_le_iff₀ hdR).mpr
    have hnγ := Real.rpow_pos_of_pos hn0 γ
    exact ((le_div_iff₀ hnγ).mpr hRaw).trans_eq (by ring)
  calc
    _ ≤ n^P * (n^β)^(K*d) * (n^(-γ))^d :=
      mul_le_mul_of_nonneg_left ((raw_factorial_ratio_bound hB hd).trans
        (pow_le_pow_left₀ (by positivity) hRadius d)) (by positivity)
    _ = n^(P+β*(K:ℝ)*(d:ℝ)-γ*(d:ℝ)) := by
      rw [← Real.rpow_natCast (n^β),← Real.rpow_natCast (n^(-γ)),
        ← Real.rpow_mul hn0.le,← Real.rpow_mul hn0.le,← Real.rpow_add hn0,
        ← Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    _ ≤ n^(-A) := Real.rpow_le_rpow_of_exponent_le hn (by nlinarith only [hBalance])

end JSP960.TrueFourCycle

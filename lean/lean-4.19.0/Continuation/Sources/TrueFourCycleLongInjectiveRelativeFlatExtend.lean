module

public import TrueFourCycleLongInjectiveRelativeFlatCalibrate
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem longInjective_power_row_sandwich (K : Matrix I I ℝ) (hK : ∀ i j,0≤K i j)
    (ε : ℝ) (hε : 0≤ε) (hε₁ : ε≤1)
    (hRow : ∀ i, |(∑ j,K i j)-1|≤ε) (m : ℕ) (x : I) :
    (1-ε)^m≤(∑ y,(K^m) x y) ∧ (∑ y,(K^m) x y)≤(1+ε)^m := by
  classical
  induction m generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ m hm =>
    have H : (∑ y,(K^(m+1)) x y)=∑ i,K x i*(∑ y,(K^m) i y) := by
      simp only [pow_succ',Matrix.mul_apply,Finset.mul_sum]
      exact sum_comm
    have hLo : 1-ε≤∑ i,K x i := by have h := (abs_le.mp (hRow x)).1; linarith
    have hHi : (∑ i,K x i)≤1+ε := by have h := (abs_le.mp (hRow x)).2; linarith
    rw [H]
    constructor
    · calc
        _ ≤ (∑ i,K x i)*(1-ε)^m := by
          rw [pow_succ,mul_comm ((1-ε)^m)]
          exact mul_le_mul_of_nonneg_right hLo (pow_nonneg (sub_nonneg.mpr hε₁) m)
        _ ≤ _ := by
          rw [Finset.sum_mul]
          exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hm i).1 (hK x i))
    · calc
        _ ≤ (∑ i,K x i)*(1+ε)^m := by
          rw [Finset.sum_mul]
          exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hm i).2 (hK x i))
        _ ≤ _ := by
          rw [pow_succ,mul_comm ((1+ε)^m)]
          exact mul_le_mul_of_nonneg_right hHi (by positivity)

/-- The later positive steps do not need a spectral estimate: their
only effect is the true row-sum error, after the fixed flat block. -/
theorem longInjective_relative_flat_extend (K : Matrix I I ℝ) (hK : ∀ i j,0≤K i j)
    (hPow : ∀ k i j,0≤(K^k) i j)
    (ε δ c : ℝ) (hε : 0≤ε) (hε₁ : ε≤1) (hδ : 0≤δ) (hδ₁ : δ≤1) (hc : 0≤c)
    (hRow : ∀ i, |(∑ j,K i j)-1|≤ε) (m q : ℕ)
    (hBase : ∀ i j, |(K^q) i j-c|≤δ*c) (x z : I) :
    (1-ε)^m*((1-δ)*c)≤(K^(m+q)) x z ∧
      (K^(m+q)) x z≤(1+ε)^m*((1+δ)*c) := by
  have hCLo : 0≤(1-δ)*c := mul_nonneg (sub_nonneg.mpr hδ₁) hc
  have hCHi : 0≤(1+δ)*c := by positivity
  have hBLo (y : I) : (1-δ)*c≤(K^q) y z := by
    have h := (abs_le.mp (hBase y z)).1
    nlinarith
  have hBHi (y : I) : (K^q) y z≤(1+δ)*c := by
    have h := (abs_le.mp (hBase y z)).2
    nlinarith
  have H := longInjective_power_row_sandwich K hK ε hε hε₁ hRow m x
  rw [pow_add,Matrix.mul_apply]
  constructor
  · calc
      _ ≤ (∑ y,(K^m) x y)*((1-δ)*c) := mul_le_mul_of_nonneg_right H.1 hCLo
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (hBLo y) (hPow m x y))
  · calc
      _ ≤ (∑ y,(K^m) x y)*((1+δ)*c) := by
        rw [Finset.sum_mul]
        exact sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (hBHi y) (hPow m x y))
      _ ≤ _ := mul_le_mul_of_nonneg_right H.2 hCHi

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPowerRows
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_lower_bernoulli (δ : ℝ) (_h0 : 0≤δ) (h1 : δ≤1) (k : ℕ) :
    1-(k:ℝ)*δ≤(1-δ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc
      _ ≤ (1-(k:ℝ)*δ)*(1-δ) := by push_cast; nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg δ)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)

theorem off_long_root_upper_bernoulli_defect (δ : ℝ) (h0 : 0≤δ) (k : ℕ) :
    (1+δ)^k-1≤(k:ℝ)*δ*(1+δ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hA := mul_le_mul_of_nonneg_right ih (show 0≤1+δ by positivity)
    have hB : δ≤δ*((1+δ)^k*(1+δ)) := by
      apply le_mul_of_one_le_right h0
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    push_cast
    linarith only [hA,hB]

theorem off_long_root_link_pow_row_error
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : ∀ i j,0≤P i j) (δ : ℝ)
    (hδ : 0≤δ) (h1 : δ≤1) (hRow : ∀ i,|(∑ j,P i j)-1|≤δ)
    (k : ℕ) (i : I) :
    |(∑ j,(P^k) i j)-1|≤(k:ℝ)*δ*(1+δ)^k := by
  obtain ⟨hLo,hUp⟩ := off_long_root_link_pow_rows P hP δ hδ h1 hRow k i
  have hPow : 1≤(1+δ)^k := one_le_pow₀ (by linarith)
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [(off_long_root_lower_bernoulli δ hδ h1 k).trans hLo,
      le_mul_of_one_le_right (show 0≤(k:ℝ)*δ by positivity) hPow]
  · exact (sub_le_sub_right hUp 1).trans (off_long_root_upper_bernoulli_defect δ hδ k)

theorem off_long_root_residual_pow_column_error
    {I : Type*} [Fintype I] [DecidableEq I] (E : Matrix I I ℝ) (D δ : ℝ)
    (hD : 0≤D) (hδ : 0≤δ)
    (hAbs : ∀ j,∑ i, |E i j|≤D) (hSum : ∀ j,|∑ i,E i j|≤δ)
    (k : ℕ) (j : I) :
    |∑ i,(E^(k+1)) i j|≤D^k*δ := by
  induction k generalizing j with
  | zero => simpa using hSum j
  | succ k ih =>
    have hMul : (∑ i,(E^(k+1+1)) i j)=∑ u,(∑ i,(E^(k+1)) i u)*E u j := by
      simp_rw [pow_succ E (k+1),Matrix.mul_apply,Finset.sum_mul]
      exact Finset.sum_comm
    rw [hMul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ u,(D^k*δ)*|E u j| := by
        apply Finset.sum_le_sum
        intro u _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ih u) (abs_nonneg _)
      _ ≤ _ := by
        rw [←Finset.mul_sum,pow_succ]
        calc
          _ ≤ (D^k*δ)*D := mul_le_mul_of_nonneg_left (hAbs j) (by positivity)
          _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

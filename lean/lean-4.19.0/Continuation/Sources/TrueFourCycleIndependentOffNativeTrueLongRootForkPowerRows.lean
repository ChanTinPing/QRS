module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRelativeFiniteEntry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_link_pow_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : ∀ i j,0≤P i j) (k : ℕ) (i j : I) :
    0≤(P^k) i j := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _=>mul_nonneg (hP i u) (ih u)

theorem off_long_root_link_pow_rows
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : ∀ i j,0≤P i j) (δ : ℝ)
    (hδ : 0≤δ) (h1 : δ≤1) (hRow : ∀ i,|(∑ j,P i j)-1|≤δ)
    (k : ℕ) (i : I) :
    (1-δ)^k≤(∑ j,(P^k) i j) ∧ (∑ j,(P^k) i j)≤(1+δ)^k := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    have hSum :
        (∑ j,(P^(k+1)) i j) = ∑ u,P i u*(∑ j,(P^k) u j) := by
      simp_rw [pow_succ' P k,Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_comm
    rw [hSum]
    have hb := abs_le.mp (hRow i)
    constructor
    · calc
        _ = (1-δ)*(1-δ)^k := by rw [pow_succ']
        _ ≤ (∑ u,P i u)*(1-δ)^k :=
          mul_le_mul_of_nonneg_right (by linarith only [hb.1]) (pow_nonneg (by linarith) _)
        _ ≤ _ := by rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (ih u).1 (hP i u))
    · calc
        _ ≤ ∑ u,P i u*(1+δ)^k :=
          Finset.sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (ih u).2 (hP i u))
        _ = (∑ u,P i u)*(1+δ)^k := by rw [Finset.sum_mul]
        _ ≤ (1+δ)*(1+δ)^k :=
          mul_le_mul_of_nonneg_right (by linarith only [hb.2]) (by positivity)
        _ = _ := by rw [pow_succ']

theorem off_long_root_link_pow_entry_of_rows
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : ∀ i j,0≤P i j) (h δ : ℝ)
    (hδ : 0≤δ) (h1 : δ≤1) (hRow : ∀ i,|(∑ j,P i j)-1|≤δ)
    (hCap : ∀ i j,P i j≤h⁻¹) (k : ℕ) (i j : I) :
    (P^(k+1)) i j≤(1+δ)^k/h := by
  rw [pow_succ,Matrix.mul_apply,div_eq_mul_inv]
  calc
    _ ≤ ∑ u,(P^k) i u*h⁻¹ :=
      Finset.sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (hCap u j)
        (off_long_root_link_pow_nonneg P hP k i u))
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right (off_long_root_link_pow_rows P hP δ hδ h1 hRow k i).2
      -- Physical density is nonnegative because the positive cap
      -- must dominate a nonnegative actual entry.
      exact (hP i j).trans (hCap i j)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

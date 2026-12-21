module

public import CriticalQueryTrueResidualSimplePathsNativeCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators

/-- At equal physical focus the fresh gate spends no extra link step.
The exclusions here are all positive-path labels, not just endpoints. -/
theorem off_fresh_tip_card_close {V : Type*} [DecidableEq V]
    (neighbors used : Finset V) (h z : ℝ)
    (hN : |(neighbors.card:ℝ)-h|≤z) :
    |((neighbors\used).card:ℝ)-h|≤z+(used.card:ℝ) := by
  have H := card_sdiff_add_card_inter neighbors used
  have H' : ((neighbors\used).card:ℝ)+((neighbors∩used).card:ℝ)=neighbors.card := by
    exact_mod_cast H
  have HC : ((neighbors∩used).card:ℝ)≤used.card := by
    exact_mod_cast card_le_card (inter_subset_right : neighbors∩used⊆used)
  rw [show ((neighbors\used).card:ℝ)-h =
      ((neighbors.card:ℝ)-h)-((neighbors∩used).card:ℝ) by linarith]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0≤((neighbors∩used).card:ℝ))]
  exact add_le_add hN HC

/-- Multiply by the genuine per-path list of fresh eligible tips. This
keeps the counts heterogeneous until the one relative-error estimate;
it never replaces a short return count by a mean. -/
theorem off_fresh_sum_tip_counts_close {ι : Type*}
    (paths : Finset ι) (tips : ι→ℝ) (h A δ : ℝ)
    (hh : 0≤h) (hA : 0≤A) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hPaths : |(paths.card:ℝ)-A|≤δ*A)
    (hTips : ∀ i∈paths, |tips i-h|≤δ*h) :
    |(∑ i∈paths,tips i)-A*h|≤3*δ*A*h := by
  have h₁ : |(∑ i∈paths,tips i)-((paths.card:ℝ)*h)|≤(paths.card:ℝ)*(δ*h) := by
    rw [show (∑ i∈paths,tips i)-((paths.card:ℝ)*h) =
        ∑ i∈paths,(tips i-h) by rw [sum_sub_distrib]; simp]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hTips).trans_eq (by simp))
  have h₂ : |(paths.card:ℝ)-A| * h ≤ δ*A*h :=
    mul_le_mul_of_nonneg_right hPaths hh
  have h₃ : (paths.card:ℝ)≤2*A := by
    have hP := (abs_le.mp hPaths).2
    nlinarith only [hP,mul_le_mul_of_nonneg_right hδ1 hA]
  calc
    _ ≤ |(∑ i∈paths,tips i)-((paths.card:ℝ)*h)|+|(paths.card:ℝ)*h-A*h| :=
      abs_sub_le _ _ _
    _ ≤ (paths.card:ℝ)*(δ*h)+δ*A*h := by
      rw [← sub_mul,abs_mul,abs_of_nonneg hh]
      exact add_le_add h₁ h₂
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hδ hh)
      linarith

#print axioms off_fresh_tip_card_close
#print axioms off_fresh_sum_tip_counts_close
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

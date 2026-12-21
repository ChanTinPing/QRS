module

public import TrueFourCycleIndependentOffShortOriginalRowReadout
public import TrueFourCycleIndependentOffFreshNativeAtlasGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- At a fixed two-arm chart every genuinely fresh actual third label
has the same leading common-clock price. Replace only the admitted
tips; the discarded tips are charged after this replacement. The
original native coefficients may otherwise depend on the label. -/
theorem off_short_sole_alias_sum_relative_tips
    {I : Type*} (A : Finset I) (f : I→ℝ) (η M : ℝ) (n : ℕ)
    (hCal : ∀ t∈A, |f t-(-1:ℝ)^n*M|≤η*M) :
    |(∑ t∈A,f t) - (A.card:ℝ)*((-1:ℝ)^n*M)| ≤ (A.card:ℝ)*(η*M) := by
  have hSum : (∑ t∈A,((-1:ℝ)^n*M))=(A.card:ℝ)*((-1:ℝ)^n*M) := by simp
  rw [←hSum,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t∈A,|f t-(-1:ℝ)^n*M| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t∈A,η*M := Finset.sum_le_sum hCal
    _ = _ := by simp

/-- When restoring eligible tips after absolute calibration, the
leading signed debt is exactly the missing tip count times the one
paired price. No price for a second independently sampled tip. -/
theorem off_short_sole_alias_restore_tip_count
    (kept full n : ℕ) (hK : kept≤full) (M : ℝ) (hM : 0≤M) :
    |(kept:ℝ)*((-1:ℝ)^n*M) - (full:ℝ)*((-1:ℝ)^n*M)| =
      ((full:ℝ)-kept)*M := by
  rw [←sub_mul,abs_mul,abs_mul,abs_pow]
  norm_num [abs_of_nonneg hM,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hK : (kept:ℝ)≤full))]

end
end JSP960.TrueFourCycle

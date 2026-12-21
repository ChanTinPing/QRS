module

public import TrueFourCycleNonincidentAllShapes
public import TrueFourCycleNonincidentCoupledMarginals
public import TrueFourCycleNonincidentLateWindowEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators
noncomputable section

/-- Nonincident bounds are uniform at the *same* deterministic time s.
Integrating them costs at most 1, not a supremum over random traces. -/
theorem integrated_nonincident_cutoff_bound (f : ℝ→ℝ) (B : ℝ)
    (hf : IntegrableOn f (Ioc (0:ℝ) 1)) (h : ∀ s∈Ioc (0:ℝ) 1,f s≤B) :
    (∫ s in Ioc (0:ℝ) 1,f s)≤B := by
  have hB : IntegrableOn (fun _ : ℝ=>B) (Ioc (0:ℝ) 1) := by
    exact integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  refine (setIntegral_mono_on hf hB measurableSet_Ioc h).trans_eq ?_
  simp [Measure.real]

/-- A finite joint expectation of the clipped product recovers the raw
product difference using both clip debts. The restricted row structure
is paid before this theorem; no sample selection independence enters. -/
theorem recover_unclipped_independent_product
    {X : Type*} (S : Finset X) (w rawOn rawOff clipOn clipOff E₁ E₂ E₃ : X→ℝ)
    (hw : ∀ x∈S,0≤w x)
    (h₁ : ∀ x∈S,|rawOn x-clipOn x|≤E₁ x)
    (h₂ : ∀ x∈S,|clipOn x-clipOff x|≤E₂ x)
    (h₃ : ∀ x∈S,|clipOff x-rawOff x|≤E₃ x) :
    (∑ x∈S,w x*|rawOn x-rawOff x|)≤
      (∑ x∈S,w x*E₁ x)+(∑ x∈S,w x*E₂ x)+(∑ x∈S,w x*E₃ x) := by
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rw [←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw x hx)
  have hEq : rawOn x-rawOff x =
      ((rawOn x-clipOn x)+(clipOn x-clipOff x))+(clipOff x-rawOff x) := by ring
  rw [hEq]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))) (h₃ x hx))

end
end JSP960.TrueFourCycle

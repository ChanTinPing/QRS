module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section

/-! Signed marked frame partition. Ownership is required only for
nonzero raw marks, and the complete clean-frame scores are summed
with their signs. False or duplicated owners of zero marks vanish.
This module isolates the exact finite sum/integral from the physical
proof of a unique parent-closed owner. -/
namespace JSP960.TrueFourCycle

open MeasureTheory Set
open scoped BigOperators
noncomputable section

variable {W R F : Type*}

def signedEventCut (P : Prop) (y : ℝ) : ℝ := by
  classical
  exact if P then y else 0

@[simp] theorem signedEventCut_true {P : Prop} (h : P) (y : ℝ) :
    signedEventCut P y=y := by
  classical
  simp [signedEventCut,h]

@[simp] theorem signedEventCut_false {P : Prop} (h : ¬P) (y : ℝ) :
    signedEventCut P y=0 := by
  classical
  simp [signedEventCut,h]

@[simp] theorem signedEventCut_zero (P : Prop) : signedEventCut P 0=0 := by
  classical
  simp [signedEventCut]

theorem signed_core_partition_exact_on_trace
    (M : Finset R) (C : Finset F)
    (f : R → W → ℝ) (good : R → W → Prop) (owner : F → R → W → Prop)
    (hForward : ∀ i∈M,∀ w,f i w≠0 → good i w → ∃ a∈C,owner a i w)
    (hBackward : ∀ i∈M,∀ w,∀ a∈C,f i w≠0 → owner a i w → good i w)
    (hUnique : ∀ i∈M,∀ w,∀ a∈C,∀ b∈C,f i w≠0 → owner a i w → owner b i w → a=b)
    (w : W) :
    (∑ a∈C,∑ i∈M,signedEventCut (owner a i w) (f i w)) =
      ∑ i∈M,signedEventCut (good i w) (f i w) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : f i w=0
  · simp [hz]
  · by_cases hg : good i w
    · obtain ⟨a,ha,hO⟩ := hForward i hi w hz hg
      rw [Finset.sum_eq_single_of_mem a ha,
        signedEventCut_true hO,signedEventCut_true hg]
      intro b hb hne
      exact signedEventCut_false (fun h=>hne (hUnique i hi w b hb a ha hz h hO)) _
    · rw [signedEventCut_false hg]
      apply Finset.sum_eq_zero
      intro a ha
      exact signedEventCut_false (fun h=>hg (hBackward i hi w a ha hz h)) _

theorem signed_core_partition_integral_error
    [MeasurableSpace W] (μ : Measure W)
    (M : Finset R) (C : Finset F)
    (f : R → W → ℝ) (good : R → W → Prop) (owner : F → R → W → Prop)
    (hForward : ∀ i∈M,∀ w,f i w≠0 → good i w → ∃ a∈C,owner a i w)
    (hBackward : ∀ i∈M,∀ w,∀ a∈C,f i w≠0 → owner a i w → good i w)
    (hUnique : ∀ i∈M,∀ w,∀ a∈C,∀ b∈C,f i w≠0 → owner a i w → owner b i w → a=b)
    (hInt : ∀ a∈C,Integrable (fun w=>∑ i∈M,signedEventCut (owner a i w) (f i w)) μ)
    (effective err : F → ℝ)
    (hCell : ∀ a∈C,|(∫ w,∑ i∈M,signedEventCut (owner a i w) (f i w) ∂μ)-effective a|≤err a) :
    |(∫ w,∑ i∈M,signedEventCut (good i w) (f i w) ∂μ)-(∑ a∈C,effective a)|≤∑ a∈C,err a := by
  classical
  have h :
      (∫ w,∑ i∈M,signedEventCut (good i w) (f i w) ∂μ) =
        ∑ a∈C,∫ w,∑ i∈M,signedEventCut (owner a i w) (f i w) ∂μ := by
    rw [←integral_finset_sum C hInt]
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun w=>(signed_core_partition_exact_on_trace M C f good owner hForward hBackward hUnique w).symm))
  rw [h,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hCell)

end
end JSP960.TrueFourCycle


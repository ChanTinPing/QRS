module

public import TrueFourCycleHigherOffClockSwap
public import TrueFourCycleHigherOffFiniteCells
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

/-! Draft independent whole-replica centering identity.  It applies
before a read trace is exposed (there is no conditional independence
after choosing the low-excess chart). -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators Classical
noncomputable section

theorem higher_off_private_replica_section
    {X I : Type*} [MeasurableSpace X] [Fintype I]
    (ν : Measure X) [IsProbabilityMeasure ν] (A : I → X → ℝ)
    (hA : ∀ i, Integrable (A i) ν) (x : X) :
    (∫ y : I→X, (∏ i, (A i x-A i (y i))) ∂(Measure.pi (fun _ : I=>ν))) =
      ∏ i, (A i x-(∫ z,A i z ∂ν)) := by
  letI : MeasureSpace X := ⟨ν⟩
  letI : SigmaFinite (volume : Measure X) := by change SigmaFinite ν; infer_instance
  change (∫ y : I→X, ∏ i, (A i x-A i (y i))) = _
  rw [integral_fintype_prod_eq_prod I (fun i (z : X)=>A i x-A i z)]
  apply prod_congr rfl
  intro i _
  change (∫ z,A i x-A i z ∂ν)=_
  rw [integral_sub (integrable_const _) (hA i)]
  simp

theorem higher_off_centered_whole_replica_identity
    {X I : Type*} [MeasurableSpace X] [Fintype I]
    (ν : Measure X) [IsProbabilityMeasure ν] (A : I → X → ℝ)
    (hA : ∀ i, Integrable (A i) ν)
    (hJ : Integrable (fun z : X×(I→X)=>∏ i,(A i z.1-A i (z.2 i)))
      (ν.prod (Measure.pi (fun _ : I=>ν)))) :
    (∫ z : X×(I→X), (∏ i,(A i z.1-A i (z.2 i)))
      ∂(ν.prod (Measure.pi (fun _ : I=>ν)))) =
      ∫ x, (∏ i,(A i x-(∫ y,A i y ∂ν))) ∂ν := by
  rw [integral_prod _ hJ]
  simp_rw [higher_off_private_replica_section ν A hA]

#print axioms higher_off_centered_whole_replica_identity
end
end JSP960.TrueFourCycle

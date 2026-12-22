module

public import BookPrivateCavityUnitSupport
public import TrueFourCycleHigherOffActualMaskedClockTail
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

theorem higher_off_clock_lt_one_ae {I : Type*} [Fintype I] :
    ∀ᵐ x : I→ℝ ∂(PriorityClockLaw.clockMeasure clockMeasure),∀ i,x i<1 := by
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have h₀ : ∀ᵐ t : ℝ ∂clockMeasure,t≠1 := by
    rw [ae_iff]
    simp
  have h₁ : ∀ᵐ x : I→ℝ ∂(PriorityClockLaw.clockMeasure clockMeasure),∀ i,x i≠1 := by
    apply Filter.eventually_all.2
    intro i
    exact (Measure.tendsto_eval_ae_ae (i:=i) (μ:=fun _ : I=>clockMeasure)).eventually h₀
  filter_upwards [h₁,iid_clock_coordinates_unit (I:=I)] with x hx hU i
  exact (hU i).2.lt_of_ne (hx i)

#print axioms higher_off_clock_lt_one_ae
end
end JSP960.TrueFourCycle

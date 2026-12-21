module

public import Mathlib
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

/-- Each physical core resource has one exterior clock block. A measurable
off-lifetime evaluator of each independent block gives exactly the
effective product of off-lifetime laws. No extra independence is asserted
for the two queries using the SAME physical resource. -/
theorem effective_lifetime_map_of_independent_ports {I : Type*} [Fintype I]
    {X Y : I→Type*} [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (Y i)]
    (μ : ∀ i,Measure (X i)) [∀ i,IsProbabilityMeasure (μ i)]
    (f : ∀ i,X i→Y i) (hf : ∀ i,Measurable (f i)) :
    Measure.map (fun x i=>f i (x i)) (Measure.pi μ) =
      Measure.pi (fun i=>Measure.map (f i) (μ i)) := by
  let F (x : ∀ i,X i) (i : I) := f i (x i)
  have hFM : Measurable F := measurable_pi_lambda _ (fun i=>(hf i).comp (measurable_pi_apply i))
  letI (i : I) : IsProbabilityMeasure (Measure.map (f i) (μ i)) :=
    isProbabilityMeasure_map (hf i).aemeasurable
  symm
  refine Measure.pi_eq ?_
  intro s hs
  change Measure.map F (Measure.pi μ) (Set.univ.pi s)=_
  rw [Measure.map_apply hFM (MeasurableSet.pi (countable_univ) (fun i _=>hs i))]
  have hPre : F ⁻¹' Set.univ.pi s=Set.univ.pi (fun i=>f i ⁻¹' s i) := by
    ext x
    simp [F]
  rw [hPre,Measure.pi_pi]
  apply prod_congr rfl
  intro i _
  rw [Measure.map_apply (hf i) (hs i)]

#print axioms effective_lifetime_map_of_independent_ports
end
end JSP960.TrueFourCycle

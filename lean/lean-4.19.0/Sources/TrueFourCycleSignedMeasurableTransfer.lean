module

public import TrueFourCycleCompiledSignedSweep
public import BookJointSurvivalMeasurable
@[expose] public section

/-! Trace measurability suffices for exact signed continuous
first-read transfer. This version uses the actual decode direction
so no extra encoder measurability assumption is imposed. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open MeasureTheory Filter Set
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {O K A : Type*} [DecidableEq O] [DecidableEq K]
variable [Fintype O] [Fintype K] [Countable A]

omit [DecidableEq O] [DecidableEq K] [Fintype K] in
private theorem signed_readout_measurable {X : Type*} [MeasurableSpace X]
    (kind : O → K) {r : X → (List O × A)} (hr : MeasurableFibers r)
    (score : List O × A → ℝ) :
    Measurable (fun x => if NoConflict kind (r x).1 then score (r x) else 0) := by
  classical
  intro s _
  exact hr.event (fun t => (if NoConflict kind t.1 then score t else 0) ∈ s)

theorem continuous_signed_exact_of_measurable_fibers (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O → K) (P : Program O ℝ A) (score : List O × A → ℝ)
    (hPhysical : MeasurableFibers (fun x : Tape O K ℝ =>
      (P.run (fun o => x (.inr (kind o)))).1))
    (hLogical : MeasurableFibers (fun x : Tape O K ℝ =>
      P.run (fun o => x (.inl o)))) :
    (∫ x, physicalSigned kind P score x ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x, logicalSigned kind P score x ∂(PriorityClockLaw.clockMeasure μ) := by
  have hMeas := decode_measurable_of_trace kind P (fun _ => none) hPhysical
  have hDec := coordinate_equiv_preserves μ (tapeEquiv kind P (fun _ => none)).symm hMeas
    (fun x => ⟨traceInversePerm kind (fun _ => none)
      (P.run (fun o => x (.inr (kind o)))).1,decode_as_trace_permutation kind P _ x⟩)
  have hMap : Measure.map (decode kind P (fun _ => none)) (PriorityClockLaw.clockMeasure μ) =
      PriorityClockLaw.clockMeasure μ := hDec.map_eq
  have hLogic : Measurable (logicalSigned kind P score) :=
    signed_readout_measurable kind hLogical score
  have hM : AEStronglyMeasurable (logicalSigned kind P score)
      ((PriorityClockLaw.clockMeasure μ).map (decode kind P (fun _ => none))) := by
    rw [hMap]
    exact hLogic.aestronglyMeasurable
  have h := integral_map hMeas.aemeasurable hM
  rw [hMap] at h
  refine (integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))).trans h.symm
  have he := encoded_physical_signed_eq_logical kind P score (decode kind P (fun _ => none) x)
  rw [encode_decode] at he
  exact he

end
end JSP960.TrueFourCycle

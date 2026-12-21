module

public import SATEnergyFixedWindowClauseBridge
@[expose] public section

/-! For a stream-measurable price, either rooted occurrence law gives
the same signed payment; in particular the normalization is 3α/2. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


theorem paidR (g : UnitProbe) (hg : Measurable g) (s : Bool)
    {S : Set SignedLiteralStream} (hS : MeasurableSet S) :
    (∫ v in actualVariableNamedStream ⁻¹' testedEvent s S,
      (g (actualVariableNamedStream v)).val ∂actualVariableNamedWorldLaw) =
      Boundary.rate * ∫ w in view s ⁻¹' S, (g (view s w)).val ∂rootedClauseWarningLaw := by
  have hu := testedEvent_m s hS
  let f := fun w => (g w).val
  have hm : Measurable f := measurable_subtypeVal.comp hg
  have gm : Measurable (fun w => (g (actualClauseNamedStream w)).val) :=
    hm.comp actualClauseNamedStream_measurable
  have gi := bounded (ν:=actualClauseNamedWorldLaw) gm (fun _ => (g _).property)
  calc
    _ = ∫ y in testedEvent s S,f y ∂Measure.map actualVariableNamedStream actualVariableNamedWorldLaw :=
      (setIntegral_map hu hm.aestronglyMeasurable actualVariableNamedStream_measurable.aemeasurable).symm
    _ = ∫ v in actualClauseNamedStream ⁻¹' testedEvent s S,
         (g (actualClauseNamedStream v)).val ∂actualClauseNamedWorldLaw := by
      rw [actualNamedWorld_shared_stream]
      exact setIntegral_map hu hm.aestronglyMeasurable actualClauseNamedStream_measurable.aemeasurable
    _ = _ := by
      rw [name_on gm gi hu]
      change Boundary.density * (∑ i : Fin 3,
        ∫ w in entrance i ⁻¹' testedEvent s S,(g (entrance i w)).val ∂actualClauseSignedWordBase) = _
      rw [sum_charge g hg s hS,← mul_assoc]
      congr 1
      change Boundary.density * (3/2) = 3*Boundary.density/2
      ring

#print axioms paidR
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


module

public import SATEnergyPhysicalSlotEnvironment
@[expose] public section

noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.ER
namespace Response.SATModel.EnergyBridge

theorem actualWeightedSlot_at_measurable (b : Bool) (H : UnitInterval→ℝ≥0∞)
    (hH : Measurable H) (x : UnitInterval) : Measurable (actualWeightedSlot b H x) := by
  let A := UnitInterval×(UnitInterval×UnitInterval)
  let f := fun p : UnitInterval×A => actualWeightedSlot b H p.1 p.2
  let e := fun z : A => (x,z)
  have hf : Measurable f := actualWeightedSlot_measurable b H hH
  have he : Measurable e := measurable_const.prodMk measurable_id
  change Measurable (f ∘ e)
  exact hf.comp he

#print axioms actualWeightedSlot_at_measurable
end Response.SATModel.EnergyBridge

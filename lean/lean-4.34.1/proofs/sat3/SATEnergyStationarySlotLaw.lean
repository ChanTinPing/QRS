module

public import SATEnergyMarkedSlotMobius
@[expose] public section

/-! Preserve genuine endpoint marginals while using nonnegative energy
tests on a marked branch. Finite depth alone is enough for this law. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

theorem stationary_windowField_law (d : ℕ) :
    Measure.map (windowField d) (bareWindowLaw d).toMeasure =
      Response.SATModel.Boundary.prior.toMeasure := by
  induction d with
  | zero =>
    change Measure.map id Response.SATModel.Boundary.prior.toMeasure=_
    exact Measure.map_id
  | succ d ih =>
    have he : windowField (d+1)=windowField d ∘ coarseWindow d :=
      funext (fun p => (coarseWindow_preserves_field d p).symm)
    rw [he,← Measure.map_map (windowField_meas d) (coarseWindow_meas d),bareWindowLaw_projective,ih]

def physicalSignedSlot (negative : Bool) (z : UnitInterval×(UnitInterval×UnitInterval)) : LeafMobius :=
  if negative then (slopePairAt z).2 else (slopePairAt z).1

def physicalMarkedReport (negative : Bool) (x : UnitInterval) (z : UnitInterval×(UnitInterval×UnitInterval)) :
    UnitInterval :=
  if negative then Response.SAT.report z.2.2 (attackedArm z.2.1 z.1 x)
    else Response.SAT.report (attackedArm z.2.1 z.1 x) z.2.2

theorem physicalMarkedReport_measurable (negative : Bool) :
    Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      physicalMarkedReport negative p.1 p.2) := by
  have hA : Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      attackedArm p.2.2.1 p.2.1 p.1) := by
    unfold attackedArm
    exact Response.SAT.mult_cont.measurable.comp ((measurable_snd.snd.fst).prodMk
      (Response.SAT.avoid_cont.measurable.comp (measurable_fst.prodMk measurable_snd.fst)))
  have hD : Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      p.2.2.2) := measurable_snd.snd.snd
  cases negative
  · change Measurable (Function.uncurry Response.SAT.report ∘
      (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
        (attackedArm p.2.2.1 p.2.1 p.1,p.2.2.2)))
    exact report_meas.comp (hA.prodMk hD)
  · change Measurable (Function.uncurry Response.SAT.report ∘
      (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
        (p.2.2.2,attackedArm p.2.2.1 p.2.1 p.1)))
    exact report_meas.comp (hD.prodMk hA)

theorem physicalSlotSlopeSq_measurable (negative : Bool) :
    Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      ENNReal.ofReal (((physicalSignedSlot negative p.2).slope p.1.val)^2)) := by
  have hx := measurable_subtypeVal.comp (measurable_fst :
    Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) => p.1))
  have hb := measurable_subtypeVal.comp (measurable_snd.fst :
    Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) => p.2.1))
  have hA := measurable_subtypeVal.comp (measurable_snd.snd.fst :
    Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) => p.2.2.1))
  have hD := measurable_subtypeVal.comp (measurable_snd.snd.snd :
    Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) => p.2.2.2))
  have hU : Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      fieldU p.2.2.1.val p.2.2.2.val) := by unfold fieldU fieldW; fun_prop
  have hV : Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      fieldV p.2.2.1.val p.2.2.2.val) := by unfold fieldV fieldW; fun_prop
  have hC : Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      fieldC p.2.2.1.val p.2.2.2.val) := by unfold fieldC fieldW; fun_prop
  cases negative
  · change Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      ENNReal.ofReal (((LeafMobius.positiveSign
        (fieldU p.2.2.1.val p.2.2.2.val) (fieldV p.2.2.1.val p.2.2.2.val)
        (fieldC p.2.2.1.val p.2.2.2.val) p.2.1.val).slope p.1.val)^2))
    unfold LeafMobius.positiveSign LeafMobius.slope LeafMobius.den
    dsimp only
    fun_prop
  · change Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      ENNReal.ofReal (((LeafMobius.negativeSign (fieldV p.2.2.1.val p.2.2.2.val)
        p.2.1.val).slope p.1.val)^2))
    unfold LeafMobius.negativeSign LeafMobius.slope LeafMobius.den
    dsimp only
    fun_prop

def actualSlotSquare (negative : Bool) (x : UnitInterval) (z : UnitInterval×(UnitInterval×UnitInterval)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (((physicalSignedSlot negative z).slope x.val)^2)

theorem actualSlotSquare_measurable (negative : Bool) :
    Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      actualSlotSquare negative p.1 p.2) := by
  exact physicalSlotSlopeSq_measurable negative

def actualWeightedSlot (negative : Bool) (H : UnitInterval→ℝ≥0∞)
    (x : UnitInterval) (z : UnitInterval×(UnitInterval×UnitInterval)) : ℝ≥0∞ :=
  actualSlotSquare negative x z * H (physicalMarkedReport negative x z)

theorem actualWeightedSlot_measurable (negative : Bool) (H : UnitInterval→ℝ≥0∞) (hH : Measurable H) :
    Measurable (fun p : UnitInterval×(UnitInterval×(UnitInterval×UnitInterval)) =>
      actualWeightedSlot negative H p.1 p.2) :=
  (actualSlotSquare_measurable negative).mul (hH.comp (physicalMarkedReport_measurable negative))

#print axioms stationary_windowField_law
#print axioms actualWeightedSlot_measurable
end Response.SATModel.EnergyBridge

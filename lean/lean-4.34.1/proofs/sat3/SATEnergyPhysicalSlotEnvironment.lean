module

public import SATEnergyStationarySlotLaw
public import SATEnergyPoissonCampbellNonnegative
@[expose] public section

/-! Genuine slot environment: the marked child's sibling and the two
unmarked Poisson arm cofactors have the actual stationary law. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

variable {X : Type} [MeasurableSpace X] (P : ProbabilityMeasure X)

def childPairPrior : ProbabilityMeasure (X×X) :=
  ⟨P.toMeasure.prod P.toMeasure,inferInstance⟩

def physicalChildArmPrior (d : ℝ) : ProbabilityMeasure (CountedReport (X×X)) :=
  countedPoisson d (childPairPrior P)

def fieldArmRead (f : X→UnitInterval) (u : CountedReport (X×X)) : UnitInterval :=
  bareArmValue (rawRead (Prod.map f f) u)

theorem fieldArmRead_measurable {f : X→UnitInterval} (hf : Measurable f) :
    Measurable (fieldArmRead f) := bareArmValue_meas.comp (rawRead_meas (hf.prodMap hf))

theorem fieldArmRead_push {f : X→UnitInterval} (hf : Measurable f) (ρ : Law)
    (hμ : Measure.map f P.toMeasure=ρ.toMeasure) (d : ℝ) :
    Measure.map (fieldArmRead f) (physicalChildArmPrior P d).toMeasure = (armPrior d ρ).toMeasure := by
  let Q : ProbabilityMeasure Response.SAT.Input := ⟨independent ρ ρ,inferInstance⟩
  have hPair : ProbabilityMeasure.map (childPairPrior P) (Prod.map f f)=Q := by
    apply Subtype.ext
    change Measure.map (Prod.map f f) (P.toMeasure.prod P.toMeasure)=ρ.toMeasure.prod ρ.toMeasure
    rw [← Measure.map_prod_map _ _ hf hf,hμ]
  unfold fieldArmRead physicalChildArmPrior
  change Measure.map (bareArmValue ∘ rawRead (Prod.map f f)) (countedPoisson d (childPairPrior P)).toMeasure=_
  rw [← Measure.map_map bareArmValue_meas (rawRead_meas (hf.prodMap hf)),
    countedPoisson_map d (childPairPrior P) (hf.prodMap hf),hPair]
  change Measure.map bareArmValue (countedPoisson d Q).toMeasure = _
  rw [counted_readArm ρ d,physicalArm_prior_Poisson]

def ennActualSignedStep (ρ : Law) (d : ℝ) (negative : Bool) (H : UnitInterval→ℝ≥0∞)
    (x : UnitInterval) : ℝ≥0∞ :=
  ∫⁻ z, actualWeightedSlot negative H x z ∂slopeSiblingLaw ρ d

theorem ennActualSignedStep_measurable (ρ : Law) (d : ℝ) (negative : Bool) (H : UnitInterval→ℝ≥0∞)
    (hH : Measurable H) : Measurable (ennActualSignedStep ρ d negative H) :=
  (actualWeightedSlot_measurable negative H hH).lintegral_prod_right'

def ennActualSquaredStep (ρ : Law) (d : ℝ) (H : UnitInterval→ℝ≥0∞) (x : UnitInterval) : ℝ≥0∞ :=
  2 * ENNReal.ofReal d * (ennActualSignedStep ρ d false H x+ennActualSignedStep ρ d true H x)

theorem ennActualSquaredStep_measurable (ρ : Law) (d : ℝ) (H : UnitInterval→ℝ≥0∞)
    (hH : Measurable H) : Measurable (ennActualSquaredStep ρ d H) :=
  measurable_const.mul ((ennActualSignedStep_measurable ρ d false H hH).add
    (ennActualSignedStep_measurable ρ d true H hH))

theorem physicalSiblingEnvironment_push {f : X→UnitInterval} (hf : Measurable f) (ρ : Law)
    (hμ : Measure.map f P.toMeasure=ρ.toMeasure) (d : ℝ) :
    Measure.map (Prod.map f (Prod.map (fieldArmRead f) (fieldArmRead f)))
      (P.toMeasure.prod ((physicalChildArmPrior P d).toMeasure.prod (physicalChildArmPrior P d).toMeasure)) =
      slopeSiblingLaw ρ d := by
  rw [← Measure.map_prod_map _ _ hf ((fieldArmRead_measurable hf).prodMap (fieldArmRead_measurable hf)),
    hμ,← Measure.map_prod_map _ _ (fieldArmRead_measurable hf) (fieldArmRead_measurable hf)]
  simp_rw [fieldArmRead_push P hf ρ hμ d]
  rfl

#print axioms fieldArmRead_push
#print axioms physicalSiblingEnvironment_push
#print axioms ennActualSquaredStep_measurable
end Response.SATModel.EnergyBridge

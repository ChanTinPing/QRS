module

public import SATEnergyActualGlobalWarnings
@[expose] public section

/-!
# Exact conditional root bit after retaining the entire bare half

This is the true conditioning relation needed to normalize a clause
or edge rooted experiment. It concerns the entire bare environment,
not just an equality between unconditional scalar marginals.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

def bitInCode (S : TrueAddressCode) : Bool := decide ([] ∈ S)

def physicalWarningBitKernel : Kernel WholeHalf Bool :=
  (actualTapeSpec.conditionalTape 0).map bitInCode

instance : IsMarkovKernel physicalWarningBitKernel :=
  ⟨fun p => ⟨by
    have hm : Measurable bitInCode := Measurable.of_discrete
    rw [physicalWarningBitKernel,Kernel.map_apply _ hm,Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩⟩

theorem bitInCode_leaf (p : WholeHalf) (b : Bool) : bitInCode (tapeCode 0 p b) = b := by
  cases b <;> simp [bitInCode,tapeCode,boundedAddresses,tapeAt]

theorem physicalWarningBitKernel_actual (p : WholeHalf) (hp : goodBare p) :
    physicalWarningBitKernel p = probeMeasure (booleanProbe (p 0).val (p 0).property) := by
  have hm : Measurable bitInCode := Measurable.of_discrete
  rw [physicalWarningBitKernel,Kernel.map_apply _ hm,actualTapeSpec_exact 0 p hp]
  unfold exactEncodedLaw physicalTapeMeasure
  rw [Measure.map_map hm Measurable.of_discrete,probeMeasure_push]
  congr 1
  unfold codeTapeLaw
  apply law_ext
  intro f
  rw [avg_push,avg_push]
  apply congrArg (Probe.avg (physicalTapeLaw 0 p))
  funext b
  change f (bitInCode (tapeCode 0 p b)) = f b
  rw [bitInCode_leaf]

theorem physicalWarningBitKernel_true (p : WholeHalf) (hp : goodBare p) :
    physicalWarningBitKernel p {true} = ENNReal.ofReal (p 0).val := by
  rw [physicalWarningBitKernel_actual p hp,probeMeasure_apply]
  congr 1
  exact booleanProbe_true _ _

def rootBitWithBare (r : MarkedPath) := ((r 0).1,warningRead r [])

theorem rootBitWithBare_law :
    Measure.map rootBitWithBare jointBareWarningLaw = wholeBareLaw ⊗ₘ physicalWarningBitKernel := by
  let f : WholeHalf × TrueAddressCode → WholeHalf × Bool := Prod.map id bitInCode
  have hb : Measurable bitInCode := Measurable.of_discrete
  have hf : Measurable f := measurable_id.prodMap hb
  change Measure.map (f ∘ (fun r : MarkedPath => r 0)) jointBareWarningLaw = _
  rw [← Measure.map_map hf (measurable_pi_apply 0),jointBareWarningLaw_window]
  ext S hS
  rw [Measure.map_apply hf hS,Measure.compProd_apply (hS.preimage hf),Measure.compProd_apply hS]
  congr 1
  funext p
  rw [physicalWarningBitKernel,Kernel.map_apply _ hb,Measure.map_apply hb (hS.preimage measurable_prodMk_left)]
  rfl

#print axioms physicalWarningBitKernel_actual
#print axioms physicalWarningBitKernel_true
#print axioms rootBitWithBare_law
end Response.SATModel.EnergyBridge
module

public import SATReverseTrueOrigin
@[expose] public section

/-! The same signed-origin integral in the native two-arm × sibling
coordinates used by the squared derivative certificate. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory ProbabilityTheory Filter Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def trueSibling (p : WholeHalf) : UnitInterval :=
  ⟨bareRound.U p,(bareRound.U_range p).1,(bareRound.U_range p).2.le⟩

theorem trueSibling_measurable : Measurable trueSibling := bareRound.measU.subtype_mk

theorem trueSibling_law : Measure.map trueSibling wholeBareLaw = Boundary.prior.toMeasure := by
  have h : trueSibling =ᵐ[wholeBareLaw] (fun p => p 0) := by
    filter_upwards [bareValid_ae] with p hp
    exact Subtype.ext (bareRound_actual p hp).2.2
  rw [Measure.map_congr h]
  exact wholeBareLaw_readField 0

theorem trueBareBranches_law :
    Measure.map bareRound.twoBare wholeBareLaw =
      Response.SAT.independent NorthRoundState.barePrior NorthRoundState.barePrior :=
  actualNorthRound_bareLaw unassignedTime 0 0

def nativeOrigin (x : ℝ) (z : Response.SAT.Input × UnitInterval) : ℝ :=
  positiveOrigin (fieldU z.1.1.val z.1.2.val) (fieldV z.1.1.val z.1.2.val)
    (fieldC z.1.1.val z.1.2.val) z.2.val x +
    negativeOrigin (fieldV z.1.1.val z.1.2.val) z.2.val x

def nativeBranchLaw : Measure (Response.SAT.Input × UnitInterval) :=
  (Response.SAT.independent NorthRoundState.barePrior NorthRoundState.barePrior).prod Boundary.prior.toMeasure

theorem trueOrigin_nativeLaw :
    Measure.map (Prod.map bareRound.twoBare trueSibling) trueOriginEnv.law = nativeBranchLaw := by
  change Measure.map (Prod.map bareRound.twoBare trueSibling) (wholeBareLaw.prod wholeBareLaw) = _
  rw [← Measure.map_prod_map _ _ bareRound.measTwoBare trueSibling_measurable,
    trueBareBranches_law,trueSibling_law]
  rfl

theorem nativeOrigin_measurable (x : ℝ) : Measurable (nativeOrigin x) := by
  unfold nativeOrigin fieldU fieldV fieldC fieldW positiveOrigin negativeOrigin markN
  fun_prop

theorem trueOrigin_nativeIntegral (x : ℝ) :
    trueOriginRate x = 2*Boundary.rate*(∫ z,nativeOrigin x z ∂nativeBranchLaw) := by
  have ht : Measurable (Prod.map bareRound.twoBare trueSibling) :=
    bareRound.measTwoBare.prodMap trueSibling_measurable
  unfold trueOriginRate OriginEnvironment.read
  rw [← trueOrigin_nativeLaw,integral_map ht.aemeasurable (nativeOrigin_measurable x).aestronglyMeasurable]
  rfl

#print axioms trueOrigin_nativeLaw
#print axioms trueOrigin_nativeIntegral
end Response.SATModel.ReverseReport


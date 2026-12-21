module

public import SATEnergyActualNorthState
public import SATEnergyPhysicalCalibration
@[expose] public section

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Response.ER
open Response.SATModel.EnergyBridge Response.SATModel
open Response.SATSign.Schur

namespace Response.SATModel.ReverseReport
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The same bare arms, but every soft bit is unset and no assigned
soft-false mass is used. In particular this does not count a clock
request or spend an eligibility factor. -/
def noAssignments (T : NorthRoundState Ω) : NorthRoundState Ω where
  A := T.A
  D := T.D
  soft := T.C
  oldFalse := fun _ => 0
  measA := T.measA
  measD := T.measD
  measSoft := T.measC
  measOldFalse := measurable_const
  armA := T.armA
  armD := T.armD
  softRange := fun s => ⟨(T.C_pos s).le,le_rfl⟩
  falseRange := fun s => ⟨le_rfl,by change (0:ℝ) ≤ T.C s-T.C s; simp⟩

theorem noAssignments_calibrated (T : NorthRoundState Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hb : Measure.map T.twoBare μ =
      Response.SAT.independent NorthRoundState.barePrior NorthRoundState.barePrior) :
    (noAssignments T).Calibrated μ := by
  refine ⟨T.mean_bareRow μ hb,T.mean_stationary_U μ hb,?_⟩
  intro n
  simp [noAssignments,NorthRoundState.C]

def rawBareU (p : WholeHalf) : ℝ := fieldU (trueRoundA p) (trueRoundD p)
def rawBareV (p : WholeHalf) : ℝ := fieldV (trueRoundA p) (trueRoundD p)
def rawBareC (p : WholeHalf) : ℝ := fieldC (trueRoundA p) (trueRoundD p)

/-- The exact unassigned operator of XXV (9) with the true two independent
bare half-trees. The first carries the untouched off-path star; the other
supplies the sibling's outgoing field. -/
def bareWarningKernel (x : ℝ) : ℝ :=
  (3*avDensity) * (∫ p, ∫ z,
    (rawBareC p * rawBareU z)/(1-x*rawBareU z*rawBareV p) *
      northWitnessEval ((rawBareU p+x*rawBareU z*rawBareC p)/(1-x*rawBareU z*rawBareV p))
      ∂wholeBareLaw ∂wholeBareLaw)

theorem actual_bareWarning_kernel_le {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    bareWarningKernel x ≤ (97/100:ℝ)*northWitnessEval x := by
  let δ : UnitInterval := ⟨0,by norm_num,by norm_num⟩
  let T := actualNorthRound δ (0 : Fin 3) 0
  have hb := actualNorthRound_bareLaw δ (0 : Fin 3) 0
  have ht := (noAssignments T).actual_AV_response_le wholeBareLaw
    (noAssignments_calibrated T wholeBareLaw hb) hx
  have he : bareWarningKernel x = (noAssignments T).response wholeBareLaw (3*avDensity) x := by
    unfold bareWarningKernel NorthRoundState.response
    apply congrArg (fun z : ℝ => (3*avDensity) * z)
    apply integral_congr_ae
    filter_upwards [validRoundEnv_ae δ (0 : Fin 3)] with p hp
    apply integral_congr_ae
    filter_upwards [validRoundEnv_ae δ (0 : Fin 3)] with z hz
    simp [NorthRoundState.pointwiseResponse,NorthRoundState.U,NorthRoundState.V,NorthRoundState.C,
      rawBareU,rawBareV,rawBareC,noAssignments,T,actualNorthRound,hp,hz]
  rw [he]
  exact ht

end
end Response.SATModel.ReverseReport

#print axioms Response.SATModel.ReverseReport.actual_bareWarning_kernel_le

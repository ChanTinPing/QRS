module

public import SATEnergyMarkedLabelPatch
public import SATEnergyAppendedReportSplit
public import SATEnergyThreeProductRegroup
@[expose] public section

/-!
# Exact raw law of the three actual inputs of a marked relay

One physical split of the raw pre-selection experiment gives
off-path history/labels, left-child history/labels, and right-child
history/labels. All three true masses can now be multiplied under
that very experiment. The previously selected parent law is not
replaced by this independent law.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Response.ER Finset
namespace Response.SATModel.EnergyBridge

section BoolRead
variable {A : Type*} [MeasurableSpace A] (μ : Bool → Measure A) [∀ b,IsProbabilityMeasure (μ b)]

theorem measurePreserving_piBool :
    MeasurePreserving (fun x : Bool → A => (x false,x true)) (Measure.pi μ)
      ((μ false).prod (μ true)) := by
  have hm : Measurable (fun x : Bool → A => (x false,x true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  refine ⟨hm,(Measure.prod_eq fun s t hs ht => ?_).symm⟩
  have h : (fun x : Bool → A => (x false,x true)) ⁻¹' (s ×ˢ t) =
      Set.pi Set.univ (fun b => if b then t else s) := by
    ext x
    simp [Set.pi]
  rw [Measure.map_apply hm (hs.prod ht),h,Measure.pi_pi,Fintype.prod_bool]
  simp [mul_comm]
end BoolRead

instance (δ : UnitInterval) : IsProbabilityMeasure (physicalThreeLabels δ) := by
  unfold physicalThreeLabels
  infer_instance

theorem physicalThreeLabels_separate (δ : UnitInterval) :
    MeasurePreserving (fun Z : ThreeHalfLabels =>
      (readHalfLabelGroup Z 0,readHalfLabelGroup Z 1,readHalfLabelGroup Z 2))
      (physicalThreeLabels δ)
      ((isolatedLabelLaw δ).prod ((isolatedLabelLaw δ).prod (isolatedLabelLaw δ))) := by
  let μr := Measure.infinitePi (fun _ : TapeAddress => temporalSiteLabels δ)
  let μf := Measure.infinitePi (fun _ : TapeAddress => probeMeasure fairBitLaw)
  have h := measurePreserving_pair (measurePreserving_piTriple μr) (measurePreserving_piTriple μf)
  have g := measurePreserving_exchange3 (μA := μr) (μB := μf)
  exact g.comp h

def rawMarkedRelayInput (p : WholeStar) (e : WholeClauseHalf) (δ : UnitInterval) :
    Measure (ChildHistoryFamily (gatherStar (appendOpposite p e)) × ThreeHalfLabels) :=
  (rawChildHistories (gatherStar (appendOpposite p e))).prod (physicalThreeLabels δ)

def splitMarkedRelayInput (p : WholeStar) (e : WholeClauseHalf)
    (x : ChildHistoryFamily (gatherStar (appendOpposite p e)) × ThreeHalfLabels) :
      (ChildHistoryFamily (gatherStar p) × HalfClockLabels) × (MarkAndLabels × MarkAndLabels) :=
  ((restrictKeptReports p e x.1,readHalfLabelGroup x.2 0),
    (x.1 (appendedChildAt p e false),readHalfLabelGroup x.2 1),
    (x.1 (appendedChildAt p e true),readHalfLabelGroup x.2 2))

theorem rawMarkedRelayInput_split (p : WholeStar) (e : WholeClauseHalf) (δ : UnitInterval) :
    MeasurePreserving (splitMarkedRelayInput p e) (rawMarkedRelayInput p e δ)
      (((rawChildHistories (gatherStar p)).prod (isolatedLabelLaw δ)).prod
        (((physicalRoundInput δ) e.1).prod ((physicalRoundInput δ) e.2))) := by
  let q := gatherStar p
  let ν := (isolatedLabelLaw δ)
  let μ₁ := halfFullKernel e.1
  let μ₂ := halfFullKernel e.2
  have hmarks : MeasurePreserving (splitAppendedHistories p e)
      (rawChildHistories (gatherStar (appendOpposite p e)))
      ((rawChildHistories q).prod (Measure.pi fun b => halfFullKernel (if b then e.2 else e.1))) :=
    ⟨splitAppendedHistories_measurable p e,splitAppendedHistories_law p e⟩
  have hbool : MeasurePreserving (fun x : Bool → MarkedPath => (x false,x true))
      (Measure.pi fun b => halfFullKernel (if b then e.2 else e.1)) (μ₁.prod μ₂) :=
    measurePreserving_piBool _
  have hA := measurePreserving_pair
    ((measurePreserving_pair (MeasurePreserving.id (rawChildHistories q)) hbool).comp hmarks)
    (physicalThreeLabels_separate δ)
  have hB := measurePreserving_exchange
    (μA := rawChildHistories q) (μB := μ₁.prod μ₂) (μC := ν) (μD := ν.prod ν)
  have hC := measurePreserving_pair (MeasurePreserving.id ((rawChildHistories q).prod ν))
      (measurePreserving_exchange (μA := μ₁) (μB := μ₂) (μC := ν) (μD := ν))
  simp only [physicalRoundInput,Kernel.prod_apply,Kernel.const_apply,rawMarkedRelayInput]
  exact hC.comp (hB.comp hA)

#print axioms rawMarkedRelayInput_split
end Response.SATModel.EnergyBridge

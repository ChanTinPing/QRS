module

public import SATEnergyActualPositiveWordPalm
public import SATEnergyVariablePortReindexBits
public import SATEnergyPhysicalSelectedReindex
@[expose] public section

/-! The other physical sign uses the same marked-port argument after
reversing the two actual signed arm lists (and their histories).
This is a measure-preserving reindexing, not another local prior law. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

theorem previousArmSafe_swapSigns (p : WholeStar) (r : ChildHistoryFamily (gatherStar p))
    (s : Bool) (skip : Option ℕ) :
    previousArmSafe s skip (p.swap,assembledHalf _ (swapStarChildReports p r)) ↔
      previousArmSafe (!s) skip (p,assembledHalf _ r) := by
  rw [previousArmSafe_fin,previousArmSafe_fin]
  constructor
  · intro h j hj
    let i : Fin (actualArm (gatherStar p.swap) s).1 := Fin.cast (swapStar_count p s).symm j
    exact (namedHit_swap p r s i).symm.trans (h i hj)
  · intro h i hi
    let j : Fin (actualArm (gatherStar p) (!s)).1 := Fin.cast (swapStar_count p s) i
    exact (namedHit_swap p r s i).trans (h j hi)

def flipLiteralSign (d : ℕ) (w : SignedLiteralEdgeReport d) : SignedLiteralEdgeReport d :=
  (!w.1,w.2)

theorem flipLiteralSign_measurable (d : ℕ) : Measurable (flipLiteralSign d) :=
  ((measurable_of_finite Bool.not).comp measurable_fst).prodMk measurable_snd

theorem variablePortSymbol_swapSigns (d : ℕ) (p : WholeStar)
    (r : ChildHistoryFamily (gatherStar p)) (j : Fin p.2.1) :
    flipLiteralSign d (variablePortSymbol d true j.val
      (p.swap,assembledHalf _ (swapStarChildReports p r))) =
      variablePortSymbol d false j.val (p,assembledHalf _ r) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · change decide (¬ previousArmSafe false none (p.swap,assembledHalf _ (swapStarChildReports p r)) ∧
          previousArmSafe true (some j.val) (p.swap,assembledHalf _ (swapStarChildReports p r))) =
          decide (¬ previousArmSafe true none (p,assembledHalf _ r) ∧
            previousArmSafe false (some j.val) (p,assembledHalf _ r))
        rw [previousArmSafe_swapSigns,previousArmSafe_swapSigns]
        rfl
      · exact namedHit_swap p r true j

def negativePortSum (d : ℕ) (f : SignedLiteralEdgeReport d→ℝ≥0∞) (p : WholeStar) : ℝ≥0∞ :=
  ∑ j : Fin p.2.1,actualPortProbe d f false j.val p

theorem actualNegativeWordPalm (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p,negativePortSum d f p ∂wholeStarLaw)=
      ENNReal.ofReal Response.SATModel.Boundary.rate *
        ∫⁻ z,f (signedActualEdgeReport d (z,false)) ∂rootedClauseWarningLaw := by
  let g:= f ∘ flipLiteralSign d
  have hg : Measurable g := hf.comp (flipLiteralSign_measurable d)
  have hswap : MeasurePreserving (Prod.swap : WholeStar→WholeStar) wholeStarLaw wholeStarLaw :=
    Measure.measurePreserving_swap
  have hE : (∫⁻ p,negativePortSum d f p ∂wholeStarLaw) =
      ∫⁻ p,positivePortSum d g p.swap ∂wholeStarLaw := by
    apply lintegral_congr_ae
    filter_upwards [actualHalf_selectedPhysicalChildren,
      hswap.quasiMeasurePreserving.ae actualHalf_selectedPhysicalChildren] with p hOld hSwap
    change (∑ j : Fin p.2.1,actualPortProbe d f false j.val p) =
      (∑ j : Fin p.2.1,actualPortProbe d g true j.val p.swap)
    apply Finset.sum_congr rfl
    intro j _
    unfold actualPortProbe
    rw [hOld,hSwap,← selectedChildren_swapSigns p]
    have hA : Measurable (fun r=>f (variablePortSymbol d false j.val (p,r))) :=
      (hf.comp (variablePortSymbol_measurable d false j.val)).comp measurable_prodMk_left
    have hB : Measurable (fun r=>g (variablePortSymbol d true j.val (p.swap,r))) :=
      (hg.comp (variablePortSymbol_measurable d true j.val)).comp measurable_prodMk_left
    let F := fun r : MarkedPath => f (variablePortSymbol d false j.val (p,r))
    let H := fun r : MarkedPath => g (variablePortSymbol d true j.val (p.swap,r))
    have hF : Measurable F := hA
    have hH : Measurable H := hB
    change (∫⁻ r,F r ∂Measure.map (assembledHalf (gatherStar p)) (selectedPhysicalChildren p)) = _
    change _ = ∫⁻ r,H r ∂Measure.map (assembledHalf (gatherStar p.swap))
      (Measure.map (swapStarChildReports p) (selectedPhysicalChildren p))
    rw [lintegral_map hF (assembledHalf_measurable _),lintegral_map hH (assembledHalf_measurable _)]
    let J := fun u : ChildHistoryFamily (gatherStar p.swap) => H (assembledHalf (gatherStar p.swap) u)
    have hmJ : Measurable J := hH.comp (assembledHalf_measurable _)
    change _ = ∫⁻ u,J u ∂Measure.map (swapStarChildReports p) (selectedPhysicalChildren p)
    rw [lintegral_map hmJ (swapStarChildReports_law p).measurable]
    exact lintegral_congr (fun r => (congrArg f (variablePortSymbol_swapSigns d p r j)).symm)
  rw [hE,hswap.lintegral_comp (positivePortSum_measurable d hg),actualPositiveWordPalm d hg]
  rfl

#print axioms variablePortSymbol_swapSigns
#print axioms actualNegativeWordPalm
end Response.SATModel.EnergyBridge

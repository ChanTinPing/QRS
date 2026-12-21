module

public import SATEnergyFullPositiveWordPalm
public import SATEnergyFullVariableWordReflection
@[expose] public section

/-! The native marked word laws for the two signs are related by a
deterministic interchange of ordered arms. Thus the positive exact
Palm formula gives the entire negative rule without a new conditioning
assumption, including its selected original address. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def nativeNegativeWordProbe (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (i : ℕ) (p : WholeStar) : ℝ≥0∞ :=
  ∫⁻ r,f (actualVariableNamedRead d ((p,r),i)) ∂halfFullKernel (gatherStar p)

def nativeNegativeWordTotal (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞)
    (p : WholeStar) : ℝ≥0∞ :=
  ∑ i : Fin p.2.1,nativeNegativeWordProbe d f i.val p

theorem actualNegativeWord_full_reflect (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞) :
    (∫⁻ p,nativeNegativeWordTotal d f p ∂wholeStarLaw)=
      ∫⁻ p,nativePositiveWordTotal d (f ∘ negativeFromPositiveNamedWord d) p ∂wholeStarLaw := by
  let g := f ∘ negativeFromPositiveNamedWord d
  have hswap : MeasurePreserving (Prod.swap : WholeStar→WholeStar) wholeStarLaw wholeStarLaw :=
    Measure.measurePreserving_swap
  have hE : (∫⁻ p,nativeNegativeWordTotal d f p ∂wholeStarLaw) =
      ∫⁻ p,nativePositiveWordTotal d g p.swap ∂wholeStarLaw := by
    apply lintegral_congr_ae
    filter_upwards [actualHalf_selectedPhysicalChildren,
      hswap.quasiMeasurePreserving.ae actualHalf_selectedPhysicalChildren] with p hOld hSwap
    change (∑ j : Fin p.2.1,nativeNegativeWordProbe d f j.val p) =
      (∑ j : Fin p.2.1,nativePositiveWordProbe d g j.val p.swap)
    apply Finset.sum_congr rfl
    intro j _
    unfold nativeNegativeWordProbe nativePositiveWordProbe
    rw [hOld,hSwap,← selectedChildren_swapSigns p]
    let F := fun r : MarkedPath=> f (actualVariableNamedRead d ((p,r),j.val))
    let H := fun r : MarkedPath=> g (actualVariableNamedRead d ((p.swap,r),p.1.1+j.val))
    have hF : Measurable F := (measurable_of_countable f).comp
      ((actualVariableNamedRead_measurable d).comp (measurable_prodMk_left.prodMk measurable_const))
    have hH : Measurable H := (measurable_of_countable g).comp
      ((actualVariableNamedRead_measurable d).comp (measurable_prodMk_left.prodMk measurable_const))
    change (∫⁻ r,F r ∂Measure.map (assembledHalf (gatherStar p)) (selectedPhysicalChildren p)) =
      ∫⁻ r,H r ∂Measure.map (assembledHalf (gatherStar p.swap))
        (Measure.map (swapStarChildReports p) (selectedPhysicalChildren p))
    rw [lintegral_map hF (assembledHalf_measurable _),lintegral_map hH (assembledHalf_measurable _)]
    let J := fun u : ChildHistoryFamily (gatherStar p.swap) => H (assembledHalf (gatherStar p.swap) u)
    have hmJ : Measurable J := hH.comp (assembledHalf_measurable _)
    change _ = ∫⁻ u,J u ∂Measure.map (swapStarChildReports p) (selectedPhysicalChildren p)
    rw [lintegral_map hmJ (swapStarChildReports_law p).measurable]
    exact lintegral_congr (fun r => (congrArg f (actualVariableNamedRead_swap d p r j)).symm)
  rw [hE,hswap.lintegral_comp (nativePositiveWordTotal_measurable d g)]

theorem actualNegativeWordPalm_full (d : ℕ) (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞) :
    (∫⁻ p,nativeNegativeWordTotal d f p ∂wholeStarLaw) =
      ENNReal.ofReal Boundary.rate * (∑' n : ℕ,ENNReal.ofReal (Response.ER.poissonMass Boundary.rate n) *
        (((n+1:ℕ):ℝ≥0∞)⁻¹ *
          (∫⁻ z,∑ i : Fin (n+1),restoredPositiveWordProbe d (f ∘ negativeFromPositiveNamedWord d) n i z
            ∂(wholeChildPrior.toMeasure.prod (piReport wholeChildPrior.toMeasure n)).prod wholeStarArm.toMeasure))) := by
  rw [actualNegativeWord_full_reflect,actualPositiveWordPalm_full]

#print axioms actualNegativeWord_full_reflect
#print axioms actualNegativeWordPalm_full
end Response.SATModel.EnergyBridge

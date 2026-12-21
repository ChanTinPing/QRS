module

public import SATReversePhysicalVariablePalm
public import SATEnergyFullNegativeWordPalm
public import SATEnergyNamedPhysicalOnwardBudget
@[expose] public section

/-! Split native actual words *including their marked position* into
the two signed Palm integrals. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem variable_complete_word_positive_negative (d : ℕ)
    (f : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞) :
    (∫⁻ z,f z ∂atWordPortLaw (actualVariableSignedWordLaw d)) =
      (∫⁻ p,nativePositiveWordTotal d f p ∂wholeStarLaw)+
      (∫⁻ p,nativePositiveWordTotal d (f ∘ negativeFromPositiveNamedWord d) p ∂wholeStarLaw) := by
  let g := f ∘ actualVariableNamedRead d
  have hg : Measurable g := (measurable_of_countable f).comp (actualVariableNamedRead_measurable d)
  have hL : Measurable (fun w : RootVariableWorld=>∑ i : Fin (actualVariableDegree w),g (w,i.val)) := by
    let G : RootVariableWorld×ℕ→ℝ≥0∞ := fun w=>∑ i : Fin w.2,g (w.1,i.val)
    have hG : Measurable G := by
      apply measurable_from_prod_countable_left
      intro n
      exact Finset.measurable_sum Finset.univ (fun i : Fin n=>fun _ =>
        hg.comp (measurable_id.prodMk measurable_const))
    exact hG.comp (measurable_id.prodMk actualVariableDegree_measurable)
  rw [← actualVariableNamedRead_word,lintegral_map (measurable_of_countable f)
    (actualVariableNamedRead_measurable d)]
  change (∫⁻ z,g z ∂namedPhysicalPorts rootedVariableMarkedLaw actualVariableDegree)=_
  rw [lintegral_namedPhysicalPorts _ actualVariableDegree_measurable hg,
    rootedVariableMarkedLaw,Measure.lintegral_compProd hL,← actualNegativeWord_full_reflect,
    ← lintegral_add_left (nativePositiveWordTotal_measurable d f)]
  apply lintegral_congr
  intro p
  let L := fun (j : Fin p.2.1) (r : MarkedPath)=>g ((p,r),j.val)
  let R := fun (j : Fin p.1.1) (r : MarkedPath)=>g ((p,r),p.2.1+j.val)
  have hL' (i : Fin p.2.1) : Measurable (L i) := hg.comp (measurable_prodMk_left.prodMk measurable_const)
  have hR' (i : Fin p.1.1) : Measurable (R i) := hg.comp (measurable_prodMk_left.prodMk measurable_const)
  rw [rootedVariableMarkedKernel,Kernel.comap_apply]
  change (∫⁻ r,∑ i : Fin (p.2.1+p.1.1),g ((p,r),i.val) ∂halfFullKernel (gatherStar p))=_
  simp_rw [Fin.sum_univ_add]
  change (∫⁻ r,(∑ i,L i r)+(∑ i,R i r) ∂halfFullKernel (gatherStar p))=_
  rw [lintegral_add_left (Finset.measurable_sum _ (fun i _=>hL' i)),
    lintegral_finsetSum _ (fun i _=>hL' i),lintegral_finsetSum _ (fun i _=>hR' i),add_comm]
  rfl

#print axioms variable_complete_word_positive_negative
end Response.SATModel.ReverseReport

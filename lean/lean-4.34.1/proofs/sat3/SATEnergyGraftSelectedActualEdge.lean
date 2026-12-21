module

public import SATEnergyUnbiasedEdgeConditional
@[expose] public section

/-! Reconstruct the whole actual variable history from the exact two
cavity sides of a selected incident edge. This is a law of the original
physical histories, not a reconstruction of just the exposed warning
bits or a resampling of old branches. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def mergeOppositeEdgeHistories (p : WholeStar) (e : WholeClauseHalf)
    (u : ChildHistoryFamily (gatherStar p.swap) × MarkedPath×MarkedPath) :
    ChildHistoryFamily (gatherStar (appendOpposite p e)) :=
  fun j => Sum.elim (swapStarChildReports p.swap u.1)
    (fun b : Bool => if b then u.2.2 else u.2.1) ((appendedIndexEquiv p e).symm j)

theorem mergeOppositeEdgeHistories_measurable (p : WholeStar) (e : WholeClauseHalf) :
    Measurable (mergeOppositeEdgeHistories p e) := by
  apply Measurable.of_eval
  intro j
  cases h : (appendedIndexEquiv p e).symm j with
  | inl c =>
    change Measurable (fun u : ChildHistoryFamily (gatherStar p.swap) × MarkedPath×MarkedPath => Sum.elim (swapStarChildReports p.swap u.1)
      (fun b : Bool=>if b then u.2.2 else u.2.1) ((appendedIndexEquiv p e).symm j))
    rw [h]
    exact (measurable_pi_apply (swapStarChild p.swap c)).comp measurable_fst
  | inr b =>
    change Measurable (fun u : ChildHistoryFamily (gatherStar p.swap) × MarkedPath×MarkedPath => Sum.elim (swapStarChildReports p.swap u.1)
      (fun b : Bool=>if b then u.2.2 else u.2.1) ((appendedIndexEquiv p e).symm j))
    rw [h]
    cases b
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd

theorem mergeOppositeEdgeHistories_split (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) :
    mergeOppositeEdgeHistories p e (splitOppositeEdgeHistories p e r)=r := by
  funext j
  obtain ⟨j,rfl⟩ := (appendedIndexEquiv p e).surjective j
  unfold mergeOppositeEdgeHistories
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl c =>
    change r (extendKeptChild p e (swapStarChild p (swapStarChild p.swap c)))=
      r (extendKeptChild p e c)
    rw [swapStarChild_twice]
  | inr b =>
    cases b <;> rfl

def graftSelectedEdge (p : WholeStar) (e : WholeClauseHalf) (r : MarkedTriple) : MarkedPath :=
  assembledHalf (gatherStar (appendOpposite p e))
    (mergeOppositeEdgeHistories p e (decodeActualChildren (gatherStar p.swap) r.1,r.2))

theorem graftSelectedEdge_measurable (p : WholeStar) (e : WholeClauseHalf) :
    Measurable (graftSelectedEdge p e) :=
  (assembledHalf_measurable _).comp ((mergeOppositeEdgeHistories_measurable p e).comp
    (((decodeActualChildren_measurable _).comp measurable_fst).prodMk measurable_snd))

set_option maxHeartbeats 1800000 in
theorem graftSelectedEdge_restore :
    ∀ᵐ w ∂wholeStarLaw.prod wholeChildPrior.toMeasure,
      graftSelectedEdge w.1 w.2 ∘ literalAppendedEdgeTriple w.1 w.2 =ᵐ[halfFullKernel (actualAppendBare w)] id := by
  let Ok (p : WholeHalf) := decodeActualChildren p ∘ assembledHalf p =ᵐ[rawChildHistories p] id
  have hh : ∀ᵐ u ∂clauseBareLaw,Ok u.1 :=
    Measure.quasiMeasurePreserving_fst.ae decodeActualChildren_assembled_ae
  have hOld : ∀ᵐ w ∂wholeStarLaw.prod wholeChildPrior.toMeasure,Ok (gatherStar w.1.swap) :=
    appendedOppositeEdgeBare_preserving.quasiMeasurePreserving.ae hh
  filter_upwards [hOld,actualAppendBare_quasiMeasurePreserving.ae decodeActualChildren_assembled_ae,
    actualAppendBare_quasiMeasurePreserving.ae actualHalf_cond_selected] with w hO hN hS
  let p := w.1
  let e := w.2
  let q := gatherStar (appendOpposite p e)
  let ν := ProbabilityTheory.cond (rawChildHistories q) (keptChildHistories q)
  have hSelected : halfFullKernel (actualAppendBare w)=Measure.map (assembledHalf q) ν := hS
  rw [hSelected]
  let F := graftSelectedEdge p e ∘ literalAppendedEdgeTriple p e
  have hF : Measurable F :=
    (graftSelectedEdge_measurable p e).comp (literalAppendedEdgeTriple_measurable p e)
  have hM : MeasurableSet {r | F r=id r} := (hF.eq measurable_id).setOf
  change ∀ᵐ r ∂Measure.map (assembledHalf q) ν,F r=id r
  apply (ae_map_iff (assembledHalf_measurable q).aemeasurable hM).2
  have hProjection : ∀ᵐ r ∂rawChildHistories q,
      decodeActualChildren (gatherStar p.swap)
        (assembledHalf (gatherStar p.swap) (splitOppositeEdgeHistories p e r).1) =
      (splitOppositeEdgeHistories p e r).1 :=
    (splitOppositeEdgeHistories_preserving p e).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae hO)
  let hAc := cond_absolutelyContinuous (μ:=rawChildHistories q) (s:=keptChildHistories q)
  filter_upwards [hAc.ae_le hN,hAc.ae_le hProjection] with r hDec hOldDec
  change decodeActualChildren q (assembledHalf q r)=r at hDec
  change graftSelectedEdge p e (literalAppendedEdgeTriple p e (assembledHalf q r))=assembledHalf q r
  unfold literalAppendedEdgeTriple graftSelectedEdge
  rw [hDec]
  let a := splitOppositeEdgeHistories p e r
  change assembledHalf q (mergeOppositeEdgeHistories p e
    (decodeActualChildren (gatherStar p.swap) (assembledHalf (gatherStar p.swap) a.1),a.2))=_
  rw [hOldDec]
  exact congrArg (assembledHalf q) (mergeOppositeEdgeHistories_split p e r)

theorem graftSelectedEdge_law :
    ∀ᵐ w ∂wholeStarLaw.prod wholeChildPrior.toMeasure,
      Measure.map (graftSelectedEdge w.1 w.2) (clauseLegalMeasure (appendedOppositeEdgeBare w)) =
      halfFullKernel (actualAppendBare w) := by
  filter_upwards [literalAppendedEdgeTriple_actual,graftSelectedEdge_restore] with w hCut hGlue
  rw [← hCut,Measure.map_map (graftSelectedEdge_measurable _ _) (literalAppendedEdgeTriple_measurable _ _),
    Measure.map_congr hGlue,Measure.map_id]

#print axioms graftSelectedEdge_restore
#print axioms graftSelectedEdge_law
end Response.SATModel.EnergyBridge

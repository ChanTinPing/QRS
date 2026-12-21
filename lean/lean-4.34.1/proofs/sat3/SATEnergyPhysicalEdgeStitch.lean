module

public import SATEnergyActualChildDecodeProduct
public import SATEnergyTrueMarkedInputProduct
public import SATEnergyActualSoftReflectionLaw
@[expose] public section

/-! A genuine inserted opposite-sign clause is read from its same old
variable branches and two new cavity children. Orient the deleted
variable half toward the marked clause by reflecting its two sign arms;
without this reflection the old-output bit would be the wrong one. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def orientedDeletedChildren (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) : ChildHistoryFamily (gatherStar p.swap) :=
  swapStarChildReports p (restrictKeptReports p e r)

def splitOppositeEdgeHistories (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) :
    ChildHistoryFamily (gatherStar p.swap) × (MarkedPath×MarkedPath) :=
  (orientedDeletedChildren p e r,r (appendedChildAt p e false),r (appendedChildAt p e true))

theorem splitOppositeEdgeHistories_preserving (p : WholeStar) (e : WholeClauseHalf) :
    MeasurePreserving (splitOppositeEdgeHistories p e)
      (rawChildHistories (gatherStar (appendOpposite p e)))
      ((rawChildHistories (gatherStar p.swap)).prod ((halfFullKernel e.1).prod (halfFullKernel e.2))) := by
  have h₁ : MeasurePreserving (splitAppendedHistories p e)
      (rawChildHistories (gatherStar (appendOpposite p e)))
      ((rawChildHistories (gatherStar p)).prod (Measure.pi fun b => halfFullKernel (if b then e.2 else e.1))) :=
    ⟨splitAppendedHistories_measurable p e,splitAppendedHistories_law p e⟩
  have h₂ : MeasurePreserving (fun x : Bool→MarkedPath => (x false,x true))
      (Measure.pi fun b => halfFullKernel (if b then e.2 else e.1)) ((halfFullKernel e.1).prod (halfFullKernel e.2)) :=
    measurePreserving_piBool _
  exact (measurePreserving_pair (swapStarChildReports_law p) h₂).comp h₁

def assembleDeletedEdge (p : WholeStar) (w : ChildHistoryFamily (gatherStar p.swap) × (MarkedPath×MarkedPath)) :
    MarkedTriple :=
  (assembledHalf (gatherStar p.swap) w.1,w.2)

theorem assembleDeletedEdge_measurable (p : WholeStar) : Measurable (assembleDeletedEdge p) :=
  ((assembledHalf_measurable (gatherStar p.swap)).comp measurable_fst).prodMk measurable_snd

theorem appendOpposite_true_safe_iff (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) :
    rootArmCodesSafe (gatherStar (appendOpposite p e)) true (childCodesAt _ 0 r) ↔
      rootArmCodesSafe (gatherStar p) true (childCodesAt _ 0 (restrictKeptReports p e r)) ∧
      ¬(rootWarning (r (appendedChildAt p e false))=true ∧ rootWarning (r (appendedChildAt p e true))=true) := by
  have hBit (b : Bool) : rootWarning (r (appendedChildAt p e b))=true ↔
      [] ∈ (r ⟨true,Fin.last p.1.1,b⟩ 0).2 := by
    have he : appendedChildAt p e b=⟨true,Fin.last p.1.1,b⟩ := rfl
    rw [he]
    change (decide ([] ∈ (r ⟨true,Fin.last p.1.1,b⟩ 0).2)=true) ↔ _
    simp only [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨appendOpposite_kept_safe p e r true h,?_⟩
    intro hnew
    exact h (Fin.last p.1.1) ⟨(hBit false).mp hnew.1,(hBit true).mp hnew.2⟩
  · rintro ⟨h,hnew⟩
    change ∀ j : Fin (p.1.1+1),
      ¬ ([] ∈ (r ⟨true,j,false⟩ 0).2 ∧ [] ∈ (r ⟨true,j,true⟩ 0).2)
    intro j
    refine Fin.lastCases ?_ (fun i=>?_) j
    · intro hn
      exact hnew ⟨(hBit false).mpr hn.1,(hBit true).mpr hn.2⟩
    · exact h i

theorem appendOpposite_false_safe_iff (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) :
    rootArmCodesSafe (gatherStar (appendOpposite p e)) false (childCodesAt _ 0 r) ↔
      rootArmCodesSafe (gatherStar p) false (childCodesAt _ 0 (restrictKeptReports p e r)) := by
  constructor
  · exact appendOpposite_kept_safe p e r false
  · intro h j
    simpa [rootArmCodesSafe,childCodesAt,finiteWarningRead,restrictKeptReports,extendKeptChild] using h j

def deletedEdgeKeep (p : WholeStar) : Set (ChildHistoryFamily (gatherStar p.swap) × (MarkedPath×MarkedPath)) :=
  (keptChildHistories (gatherStar p.swap) ×ˢ Set.univ) ∩ (assembleDeletedEdge p ⁻¹' allFalseMarksᶜ)

theorem deletedEdgeKeep_measurable (p : WholeStar) : MeasurableSet (deletedEdgeKeep p) :=
  ((keptChildHistories_measurable _).prod MeasurableSet.univ).inter
    (allFalseMarks_measurable.compl.preimage (assembleDeletedEdge_measurable p))

theorem appendOpposite_legal_exact (p : WholeStar) (e : WholeClauseHalf) :
    splitOppositeEdgeHistories p e ⁻¹' deletedEdgeKeep p = keptChildHistories (gatherStar (appendOpposite p e)) := by
  ext r
  let q := gatherStar p
  let o := gatherStar p.swap
  let rr := restrictKeptReports p e r
  let u := r (appendedChildAt p e false)
  let v := r (appendedChildAt p e true)
  have hU : rootWarning (assembledHalf o (swapStarChildReports p rr))=true ↔
      ¬rootArmCodesSafe q false (childCodesAt q 0 rr) ∧ rootArmCodesSafe q true (childCodesAt q 0 rr) := by
    simp only [rootWarning,assembledRoot_read,assembledWarning,decide_eq_true_eq,o,q,swapStarArm_safe,Bool.not_true,Bool.not_false]
  have hs : swapStarChildReports p rr ∈ keptChildHistories o ↔
      rootArmCodesSafe q false (childCodesAt q 0 rr) ∨ rootArmCodesSafe q true (childCodesAt q 0 rr) := by
    change rootArmCodesSafe o true (childCodesAt o 0 (swapStarChildReports p rr)) ∨
        rootArmCodesSafe o false (childCodesAt o 0 (swapStarChildReports p rr)) ↔ _
    rw [swapStarArm_safe,swapStarArm_safe]
    rfl
  simp only [Set.mem_preimage,deletedEdgeKeep,Set.mem_inter_iff,Set.mem_prod,Set.mem_univ,and_true,
    Set.mem_compl_iff,splitOppositeEdgeHistories,assembleDeletedEdge,orientedDeletedChildren,allFalseMarks,Set.mem_singleton_iff]
  change ((swapStarChildReports p rr ∈ keptChildHistories o) ∧
      ¬(rootWarning (assembledHalf o (swapStarChildReports p rr))=true ∧ rootWarning u=true ∧ rootWarning v=true)) ↔
    (rootArmCodesSafe (gatherStar (appendOpposite p e)) true (childCodesAt _ 0 r) ∨
     rootArmCodesSafe (gatherStar (appendOpposite p e)) false (childCodesAt _ 0 r))
  rw [hU,hs,appendOpposite_true_safe_iff,appendOpposite_false_safe_iff]
  change _ ↔ (rootArmCodesSafe q true (childCodesAt q 0 rr) ∧
      ¬(rootWarning u=true ∧ rootWarning v=true)) ∨ rootArmCodesSafe q false (childCodesAt q 0 rr)
  tauto

theorem splitOppositeEdgeHistories_selected (p : WholeStar) (e : WholeClauseHalf) :
    Measure.map (splitOppositeEdgeHistories p e)
      (ProbabilityTheory.cond (rawChildHistories (gatherStar (appendOpposite p e)))
        (keptChildHistories (gatherStar (appendOpposite p e)))) =
    ProbabilityTheory.cond
      ((rawChildHistories (gatherStar p.swap)).prod ((halfFullKernel e.1).prod (halfFullKernel e.2)))
      (deletedEdgeKeep p) := by
  rw [← appendOpposite_legal_exact,← cond_map_to_report _ (splitOppositeEdgeHistories_preserving p e).measurable
    (deletedEdgeKeep_measurable p),(splitOppositeEdgeHistories_preserving p e).map_eq]

#print axioms appendOpposite_legal_exact
#print axioms splitOppositeEdgeHistories_selected
end Response.SATModel.EnergyBridge

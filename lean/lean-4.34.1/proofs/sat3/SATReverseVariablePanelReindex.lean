module

public import SATReverseVariableArmSnapshot
public import SATEnergyPhysicalHistoryReindex
@[expose] public section

/-! Local formula for the full depth-d ordered variable word at a
literal position. Reindexing is performed on the same child reports:
the only reverse-side datum used is a clause panel. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem namedHit_after_reindex (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (r : MarkedPath) (s : Bool) (j : Fin (actualArm (gatherStar (reindexOppStar p π)) s).1) :
    namedRootClauseHit s j.val (actualHistoryReindex p π r)=
    namedRootClauseHit s (oppReindexFin p π s j).val r := by
  rw [actualHistoryReindex,namedHit_reindex,namedHit_assembled,
    decodeActualChildren_root_warning,decodeActualChildren_root_warning]
  rfl

theorem panel_after_reindex (d : ℕ) (p : WholeStar) (π : Equiv.Perm (Fin p.1.1))
    (r : MarkedPath) :
    starPanel d (reindexOppStar p π,actualHistoryReindex p π r) =
      (⟨p.1.1,(armPanel d true (p,r)).2 ∘ π⟩,armPanel d false (p,r)) := by
  apply Prod.ext
  · apply congrArg (Sigma.mk (β:=fun m=>Fin m→ClausePanel d) p.1.1)
    funext i
    exact Prod.ext rfl (namedHit_after_reindex p π r true i)
  · apply congrArg (Sigma.mk (β:=fun m=>Fin m→ClausePanel d) p.2.1)
    funext i
    exact Prod.ext rfl (namedHit_after_reindex p π r false i)

theorem graft_kept_warning (p : WholeStar) (e : WholeClauseHalf) (r : MarkedTriple)
    (c : PhysicalChildIndex (gatherStar p)) :
    rootWarning (mergeOppositeEdgeHistories p e (decodeActualChildren (gatherStar p.swap) r.1,r.2)
      (extendKeptChild p e c))=warningRead r.1 [(!c.1,c.2.1.val,c.2.2)] := by
  change rootWarning (mergeOppositeEdgeHistories p e (decodeActualChildren (gatherStar p.swap) r.1,r.2)
    (appendedIndexEquiv p e (.inl c)))=_
  unfold mergeOppositeEdgeHistories
  rw [Equiv.symm_apply_apply]
  change rootWarning (decodeActualChildren (gatherStar p.swap) r.1 (swapStarChild p.swap c))=_
  rw [decodeActualChildren_root_warning]
  rfl

theorem graft_new_warning (p : WholeStar) (e : WholeClauseHalf) (r : MarkedTriple)
    (b : Bool) :
    rootWarning (mergeOppositeEdgeHistories p e (decodeActualChildren (gatherStar p.swap) r.1,r.2)
      (appendedChildAt p e b))=rootWarning (if b then r.2.2 else r.2.1) := by
  change rootWarning (mergeOppositeEdgeHistories p e (decodeActualChildren (gatherStar p.swap) r.1,r.2)
    (appendedIndexEquiv p e (.inr b)))=_
  unfold mergeOppositeEdgeHistories
  rw [Equiv.symm_apply_apply]
  rfl

def inputPanel (d : ℕ) (e : WholeClauseHalf) (u : MarkedPath×MarkedPath) : ClausePanel d :=
  (fun k=>bareChildShape k.val e,rootWarning u.1 && rootWarning u.2)

def addPanel {d : ℕ} (s : StarPanel d) (c : ClausePanel d) : StarPanel d :=
  (⟨s.1.1+1,Fin.lastCases c s.1.2⟩,s.2)

theorem panel_after_graft (d : ℕ) (p : WholeStar) (e : WholeClauseHalf) (r : MarkedTriple) :
    starPanel d (appendOpposite p e,graftSelectedEdge p e r)=
    addPanel (starPanel d (p.swap,r.1)).swap (inputPanel d e r.2) := by
  apply Prod.ext
  · apply congrArg (Sigma.mk (β:=fun m=>Fin m→ClausePanel d) (p.1.1+1))
    funext i
    induction i using Fin.lastCases with
    | last =>
      change (fun k : Fin (d+1)=>bareChildShape k.val
        (@Fin.lastCases _ (fun _=>WholeClauseHalf) e p.1.2 (Fin.last p.1.1)),
          namedRootClauseHit true (Fin.last p.1.1).val (graftSelectedEdge p e r))=
        @Fin.lastCases _ (fun _=>ClausePanel d) (inputPanel d e r.2)
          (armPanel d false (p.swap,r.1)).2 (Fin.last p.1.1)
      simp only [Fin.lastCases_last]
      rw [show @Fin.lastCases _ (fun _=>ClausePanel d) (inputPanel d e r.2)
        (armPanel d false (p.swap,r.1)).2 (Fin.last p.1.1) = inputPanel d e r.2 from
        @Fin.lastCases_last _ (fun _=>ClausePanel d) _ _]
      refine Prod.ext ?_ ?_
      · rfl
      exact (namedHit_assembled (appendOpposite p e) _ true (Fin.last p.1.1)).trans
        (congrArg₂ (fun x y : Bool=>x&&y) (graft_new_warning p e r false) (graft_new_warning p e r true))
    | cast j =>
      change (fun k : Fin (d+1)=>bareChildShape k.val
        (@Fin.lastCases _ (fun _=>WholeClauseHalf) e p.1.2 j.castSucc),
          namedRootClauseHit true j.castSucc.val (graftSelectedEdge p e r))=
        @Fin.lastCases _ (fun _=>ClausePanel d) (inputPanel d e r.2)
          (armPanel d false (p.swap,r.1)).2 j.castSucc
      simp only [Fin.lastCases_castSucc]
      rw [show @Fin.lastCases _ (fun _=>ClausePanel d) (inputPanel d e r.2)
        (armPanel d false (p.swap,r.1)).2 j.castSucc = (armPanel d false (p.swap,r.1)).2 j from
        @Fin.lastCases_castSucc _ (fun _=>ClausePanel d) _ _ _]
      refine Prod.ext ?_ ?_
      · rfl
      exact (namedHit_assembled (appendOpposite p e) _ true j.castSucc).trans
        (congrArg₂ (fun x y : Bool=>x&&y) (graft_kept_warning p e r ⟨true,j,false⟩)
          (graft_kept_warning p e r ⟨true,j,true⟩))
  · apply congrArg (Sigma.mk (β:=fun m=>Fin m→ClausePanel d) p.2.1)
    funext j
    refine Prod.ext ?_ ?_
    · rfl
    exact (namedHit_assembled (appendOpposite p e) _ false j).trans
      (congrArg₂ (fun x y : Bool=>x&&y) (graft_kept_warning p e r ⟨false,j,false⟩)
        (graft_kept_warning p e r ⟨false,j,true⟩))

#print axioms panel_after_reindex
#print axioms panel_after_graft
end Response.SATModel.ReverseReport

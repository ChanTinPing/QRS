module

public import SATEnergyRestoredVariablePortLayer
public import SATEnergyVariablePortReindexBits
@[expose] public section

/-! The positive named Palm decoder preserves the same physical incoming
colour after undoing move-last. The whole-word and edge labels are coupled,
not identified merely by equal marginals. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

theorem inverseMoveLast_mark {n : ℕ} (j : Fin (n+1)) :
    (moveLastIndex j).symm j=Fin.last n := by
  apply (moveLastIndex j).injective
  rw [(moveLastIndex j).apply_symm_apply]
  exact (moveLastFun_at_last j).symm

theorem inverseMoveLast_kept {n : ℕ} (j : Fin (n+1)) (i : Fin n) :
    (moveLastIndex j).symm (j.succAbove i)=i.castSucc := by
  apply (moveLastIndex j).injective
  rw [(moveLastIndex j).apply_symm_apply]
  exact (moveLastFun_at_kept j i).symm

theorem restoredVariablePortBare (n : ℕ) (z : OldArmLayer n) (e : WholeClauseHalf) (j : Fin (n+1)) :
    variablePortBare true j.val (reindexOppStar (appendOpposite (starFromLayer n z) e) (moveLastIndex j).symm) =
      appendedOppositeEdgeBare (starFromLayer n z,e) := by
  let F : Fin (n+1)→WholeClauseHalf := (Fin.lastCases (motive:=fun _=>WholeClauseHalf) e z.1) ∘
    (moveLastIndex j).symm
  have hR : removeClausePort j.val (⟨n+1,F⟩ : CountedReport WholeClauseHalf)=⟨n,z.1⟩ := by
    rw [removeClausePort,dite_eq_left j.isLt]
    congr 1
    funext i
    change Fin.lastCases e z.1 ((moveLastIndex j).symm (j.succAbove i))=z.1 i
    rw [inverseMoveLast_kept,Fin.lastCases_castSucc]
  have hM : rawClauseAt j.val (⟨n+1,F⟩ : CountedReport WholeClauseHalf)=e := by
    have hj : j.val<n+1 := j.isLt
    simp only [rawClauseAt,pickCounted,hj,dite_eq_left]
    change ((F j).1,(F j).2)=e
    unfold F
    rw [Function.comp_apply,inverseMoveLast_mark,Fin.lastCases_last]
  change (gatherStar (z.2,removeClausePort j.val ⟨n+1,F⟩),rawClauseAt j.val ⟨n+1,F⟩)=_
  rw [hR,hM]
  rfl

theorem namedPositiveWord_label_at (d : ℕ) (p : WholeStar) (r : MarkedPath)
    (j : Fin p.1.1) :
    atPortLabel (actualVariableNamedRead d ((p,r),p.2.1+j.val))=variablePortSymbol d true j.val (p,r) := by
  have h : p.2.1+j.val < p.2.1+p.1.1 := Nat.add_lt_add_left j.isLt _
  change atPortLabel (if h' : p.2.1+j.val<(actualVariableSignedWord d (p,r)).1
    then ⟨actualVariableSignedWord d (p,r),⟨p.2.1+j.val,h'⟩⟩
    else defaultWordPort (defaultSignedEdge d))=_
  rw [dite_eq_left (show p.2.1+j.val<(actualVariableSignedWord d (p,r)).1 from h)]
  unfold atPortLabel actualVariableSignedWord Response.SATModel.CensusReturn.joinSignedWords
  change Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport d)
    (fun i : Fin p.2.1=>(false,(actualVariableArmWord d false (p,r)).2 i))
    (fun i : Fin p.1.1=>(true,(actualVariableArmWord d true (p,r)).2 i))
    (Fin.natAdd p.2.1 j)=_
  rw [Fin.addCases_right]
  rfl

theorem restoredVariablePortSymbol_assembled (d n : ℕ) (z : OldArmLayer n)
    (e : WholeClauseHalf) (j : Fin (n+1))
    (r : ChildHistoryFamily (gatherStar (appendOpposite (starFromLayer n z) e))) :
    let q := appendOpposite (starFromLayer n z) e
    let π := (moveLastIndex j).symm
    variablePortSymbol d true j.val (reindexOppStar q π,
      assembledHalf (gatherStar (reindexOppStar q π)) (oppReindexReports q π r)) =
      variablePortSymbol d true n (q,assembledHalf (gatherStar q) r) := by
  intro q π
  have hB : variablePortBare true j.val (reindexOppStar q π) = variablePortBare true n q :=
    (restoredVariablePortBare n z e j).trans (variablePortBare_append_last (starFromLayer n z) e).symm
  have hK := variablePortBits_reindex_last q π r j
  have hI : π j=Fin.last n := inverseMoveLast_mark j
  have h5 : variablePortBits true j.val
      (reindexOppStar q π,assembledHalf _ (oppReindexReports q π r)) =
      variablePortBits true n (q,assembledHalf _ r) :=
    hK.trans (congrArg (fun i=>variablePortBits true i (q,assembledHalf _ r))
      (congrArg Fin.val hI))
  unfold variablePortSymbol
  rw [hB,h5]

theorem actualHistoryReindex_restored_symbol (d n : ℕ) (z : OldArmLayer n)
    (e : WholeClauseHalf) (j : Fin (n+1)) (r : MarkedPath)
    (hr : assembledHalf (gatherStar (appendOpposite (starFromLayer n z) e))
      (decodeActualChildren (gatherStar (appendOpposite (starFromLayer n z) e)) r) = r) :
    let q := appendOpposite (starFromLayer n z) e
    let π := (moveLastIndex j).symm
    variablePortSymbol d true j.val (reindexOppStar q π,actualHistoryReindex q π r) =
      variablePortSymbol d true n (q,r) := by
  intro q π
  have h := restoredVariablePortSymbol_assembled d n z e j (decodeActualChildren (gatherStar q) r)
  change variablePortSymbol _ _ _ (reindexOppStar q π,actualHistoryReindex q π r) =
    variablePortSymbol d true n (q,_) at h
  rw [hr] at h
  exact h

#print axioms restoredVariablePortBare
#print axioms actualHistoryReindex_restored_symbol
end Response.SATModel.EnergyBridge

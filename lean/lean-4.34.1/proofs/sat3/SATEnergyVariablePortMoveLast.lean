module

public import SATEnergyVariablePortReindexBits
public import SATEnergyVariableLastMark
@[expose] public section

/-! The whole signed label is transported by the move-last permutation,
not only its warning bits. In particular deletion leaves the old arm
ordering unchanged. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
namespace Response.SATModel.EnergyBridge

theorem variablePortBare_remove_true (n : ℕ) (a : Fin (n+1)→WholeClauseHalf)
    (b : CountedReport WholeClauseHalf) (j : Fin (n+1)) :
    variablePortBare true j.val (⟨n+1,a⟩,b) =
      appendedOppositeEdgeBare ((⟨n,Fin.removeNth j a⟩,b),a j) := by
  simp [variablePortBare,originalSignArm,appendedOppositeEdgeBare,removeClausePort,rawClauseAt,pickCounted,j.isLt]

theorem variableSymbol_moveLast (d n : ℕ) (a : Fin (n+1)→WholeClauseHalf)
    (b : CountedReport WholeClauseHalf) (j : Fin (n+1))
    (r : ChildHistoryFamily (gatherStar (⟨n+1,a⟩,b))) :
    let p : WholeStar := (⟨n+1,a⟩,b)
    let pi := moveLastIndex j
    let q := reindexOppStar p pi
    variablePortSymbol d true j.val (p,assembledHalf _ r) =
      variablePortSymbol d true n (q,assembledHalf _ (oppReindexReports p pi r)) := by
  intro p pi q
  have hMove : pi (Fin.last n)=j := moveLastFun_at_last j
  have hBare : variablePortBare true n q = variablePortBare true j.val p := by
    change variablePortBare true n (reindexOppStar (⟨n+1,a⟩,b) (moveLastIndex j)) = _
    rw [movedSlot_is_appended]
    have h := variablePortBare_append_last ((⟨n,Fin.removeNth j a⟩,b) : WholeStar) (a j)
    exact h.trans (variablePortBare_remove_true n a b j).symm
  have hBits := variablePortBits_reindex_last p pi r (Fin.last n)
  rw [hMove] at hBits
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext k
      change literalEdgeBareRead k.val (variablePortBare true j.val p,assembledHalf _ r,assembledHalf _ r,assembledHalf _ r)=
        literalEdgeBareRead k.val (variablePortBare true n q,assembledHalf _ r,assembledHalf _ r,assembledHalf _ r)
      unfold literalEdgeBareRead
      rw [hBare]
    · exact hBits.symm

#print axioms variableSymbol_moveLast
end Response.SATModel.EnergyBridge

module

public import SATEnergyActualVariablePort
public import SATEnergyPhysicalSelectedReindex
public import SATEnergyActualMovedMark
@[expose] public section

/-! For a variable word, moving a named occurrence to the last slot uses
the same physical permutation for the histories and the two arm bits.
No word continuation or mark is resampled. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

theorem namedHit_assembled (p : WholeStar) (r : ChildHistoryFamily (gatherStar p))
    (s : Bool) (j : Fin (actualArm (gatherStar p) s).1) :
    namedRootClauseHit s j.val (assembledHalf (gatherStar p) r) =
      (rootWarning (r ⟨s,j,false⟩) && rootWarning (r ⟨s,j,true⟩)) := by
  exact congrArg₂ (fun a b : Bool => a&&b)
    (assembledHalf_warning_child (gatherStar p) r ⟨s,j,false⟩ [])
    (assembledHalf_warning_child (gatherStar p) r ⟨s,j,true⟩ [])

theorem namedHit_reindex (p : WholeStar) (pi : Equiv.Perm (Fin p.1.1))
    (r : ChildHistoryFamily (gatherStar p))
    (s : Bool) (j : Fin (actualArm (gatherStar (reindexOppStar p pi)) s).1) :
    namedRootClauseHit s j.val (assembledHalf (gatherStar (reindexOppStar p pi)) (oppReindexReports p pi r)) =
      namedRootClauseHit s (oppReindexFin p pi s j).val (assembledHalf (gatherStar p) r) := by
  rw [namedHit_assembled,namedHit_assembled]
  rfl

theorem namedHit_swap (p : WholeStar) (r : ChildHistoryFamily (gatherStar p))
    (s : Bool) (j : Fin (actualArm (gatherStar p.swap) s).1) :
    namedRootClauseHit s j.val (assembledHalf (gatherStar p.swap) (swapStarChildReports p r)) =
      namedRootClauseHit (!s) j.val (assembledHalf (gatherStar p) r) := by
  have he := namedHit_assembled p r (!s) (Fin.cast (swapStar_count p s) j)
  rw [namedHit_assembled,← show (Fin.cast (swapStar_count p s) j).val=j.val from rfl,he]
  rfl

theorem previousArmSafe_fin (p : WholeStar) (r : MarkedPath) (s : Bool) (skip : Option ℕ) :
    previousArmSafe s skip (p,r) ↔
      ∀ j : Fin (actualArm (gatherStar p) s).1, some j.val≠skip → namedRootClauseHit s j.val r=false := by
  have h : (originalSignArm p s).1=(actualArm (gatherStar p) s).1 := by cases s <;> rfl
  change (∀ j,j<(originalSignArm p s).1 → some j≠skip → namedRootClauseHit s j r=false) ↔ _
  rw [h]
  exact ⟨fun h j=>h j.val j.isLt,fun h j hj=>h ⟨j,hj⟩⟩

theorem previousArmSafe_reindex_true (p : WholeStar) (pi : Equiv.Perm (Fin p.1.1))
    (r : ChildHistoryFamily (gatherStar p)) (j : Fin p.1.1) :
    previousArmSafe true (some j.val) (reindexOppStar p pi,
      assembledHalf (gatherStar (reindexOppStar p pi)) (oppReindexReports p pi r)) ↔
      previousArmSafe true (some (pi j).val) (p,assembledHalf (gatherStar p) r) := by
  rw [previousArmSafe_fin,previousArmSafe_fin]
  constructor
  · intro h i hi
    have he := namedHit_reindex p pi r true (pi.symm i)
    change namedRootClauseHit true (pi.symm i).val
      (assembledHalf (gatherStar (reindexOppStar p pi)) (oppReindexReports p pi r)) =
      namedRootClauseHit true (pi (pi.symm i)).val (assembledHalf (gatherStar p) r) at he
    rw [pi.apply_symm_apply i] at he
    refine he.symm.trans (h (pi.symm i) ?_)
    intro hEq
    have hh : pi.symm i=j := Fin.ext (Option.some.inj hEq)
    exact hi (congrArg (fun k : Fin p.1.1=>some k.val) ((pi.apply_symm_apply i).symm.trans (congrArg pi hh)))
  · intro h i hi
    have he := namedHit_reindex p pi r true i
    change namedRootClauseHit true i.val
      (assembledHalf (gatherStar (reindexOppStar p pi)) (oppReindexReports p pi r)) =
      namedRootClauseHit true (pi i).val (assembledHalf (gatherStar p) r) at he
    refine he.trans (h (pi i) ?_)
    intro hEq
    have hh : pi i=pi j := Fin.ext (Option.some.inj hEq)
    exact hi (congrArg (fun k : Fin p.1.1=>some k.val) (pi.injective hh))

theorem previousArmSafe_reindex_false (p : WholeStar) (pi : Equiv.Perm (Fin p.1.1))
    (r : ChildHistoryFamily (gatherStar p)) :
    previousArmSafe false none (reindexOppStar p pi,
      assembledHalf (gatherStar (reindexOppStar p pi)) (oppReindexReports p pi r)) ↔
      previousArmSafe false none (p,assembledHalf (gatherStar p) r) := by
  rw [previousArmSafe_fin,previousArmSafe_fin]
  constructor <;> intro h i hi
  · exact (namedHit_reindex p pi r false i).symm.trans (h i hi)
  · exact (namedHit_reindex p pi r false i).trans (h i hi)

theorem variablePortBits_reindex_last (p : WholeStar) (pi : Equiv.Perm (Fin p.1.1))
    (r : ChildHistoryFamily (gatherStar p)) (j : Fin p.1.1) :
    variablePortBits true j.val (reindexOppStar p pi,assembledHalf _ (oppReindexReports p pi r)) =
      variablePortBits true (pi j).val (p,assembledHalf _ r) := by
  apply Prod.ext
  · change (decide (¬previousArmSafe false none _ ∧ previousArmSafe true (some j.val) _)) =
      decide (¬previousArmSafe false none _ ∧ previousArmSafe true (some (pi j).val) _)
    rw [previousArmSafe_reindex_true,previousArmSafe_reindex_false]
  · exact namedHit_reindex p pi r true j

#print axioms namedHit_reindex
#print axioms variablePortBits_reindex_last
end Response.SATModel.EnergyBridge

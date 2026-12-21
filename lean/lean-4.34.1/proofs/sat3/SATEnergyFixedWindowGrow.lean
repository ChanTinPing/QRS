module

public import SATReverseVariablePanelReindex
public import SATEnergyFixedWindowRein
@[expose] public section

/-! Keep the complete bare offspring and the physical warning pulses
when restoring the true variable. Positive owner here means the entrance
is put into the second block before optional sign reflection. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport

def grow (w : LiteralEdgeWorld) (i : Slot w.1.1) : RootVariableWorld :=
  let p := (recoverDeletedInput w.1).1
  let q := appendOpposite p w.1.2
  let π := (moveLastIndex i).symm
  (reindexOppStar q π,actualHistoryReindex q π (graftSelectedEdge p w.1.2 w.2))

theorem rawClauseAt_owner (p : CountedReport WholeClauseHalf) (i : Fin p.1) :
    rawClauseAt i.val p = p.2 i := by
  simp [rawClauseAt,pickCounted,i.isLt]

theorem rein_grow (w : LiteralEdgeWorld) (i : Slot w.1.1) :
    rein i.val w = grow w i := by
  let p := (recoverDeletedInput w.1).1
  let z : JointLayerInput p.1.1 := (((w.1.2,p.1.2),p.2),w.2)
  have he : reinInput p.1.1 w = z := by
    unfold reinInput
    have h : (fun j : Fin p.1.1 => rawClauseAt j.val p.1) = p.1.2 :=
      funext (rawClauseAt_owner p.1)
    exact congrArg (fun a => (((w.1.2,a),p.2),w.2)) h
  let j : Fin (p.1.1+1) := ⟨min i.val p.1.1,Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hj : j=i := Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  change restoredLayerVarWorld p.1.1 j (reinInput p.1.1 w) = _
  rw [hj,he]
  exact restoredLayerVarWorld_eq p.1.1 i z

theorem grow_hit (w : LiteralEdgeWorld) (i : Slot w.1.1) :
    namedRootClauseHit true i.val (grow w i).2 = (R w.2).2 := by
  let p := (recoverDeletedInput w.1).1
  let q := appendOpposite p w.1.2
  let π := (moveLastIndex i).symm
  refine (namedHit_after_reindex q π (graftSelectedEdge p w.1.2 w.2) true i).trans ?_
  change namedRootClauseHit true (π i).val (graftSelectedEdge p w.1.2 w.2) = _
  rw [show π i = Fin.last p.1.1 from inverseMoveLast_mark i]
  exact (namedHit_assembled q _ true (Fin.last p.1.1)).trans
    (congrArg₂ (fun x y : Bool=>x&&y) (graft_new_warning p w.1.2 w.2 false)
      (graft_new_warning p w.1.2 w.2 true))

theorem grow_hit_same (w : LiteralEdgeWorld) (i : Slot w.1.1)
    (j : Fin (sizes w.1.1 false)) :
    namedRootClauseHit true (i.succAbove j).val (grow w i).2 =
      pulses w.1.1 w.2.1 ⟨false,j⟩ := by
  let p := (recoverDeletedInput w.1).1
  let q := appendOpposite p w.1.2
  let π := (moveLastIndex i).symm
  rw [pulse_label]
  refine (namedHit_after_reindex q π (graftSelectedEdge p w.1.2 w.2) true (i.succAbove j)).trans ?_
  change namedRootClauseHit true (π (i.succAbove j)).val (graftSelectedEdge p w.1.2 w.2) = _
  rw [show π (i.succAbove j) = j.castSucc from inverseMoveLast_kept i j]
  exact (namedHit_assembled q _ true j.castSucc).trans
    (congrArg₂ (fun x y : Bool=>x&&y) (graft_kept_warning p w.1.2 w.2 ⟨true,j,false⟩)
      (graft_kept_warning p w.1.2 w.2 ⟨true,j,true⟩))

theorem grow_hit_other (w : LiteralEdgeWorld) (i : Slot w.1.1)
    (j : Fin (sizes w.1.1 true)) :
    namedRootClauseHit false j.val (grow w i).2 =
      pulses w.1.1 w.2.1 ⟨true,j⟩ := by
  let p := (recoverDeletedInput w.1).1
  let q := appendOpposite p w.1.2
  let π := (moveLastIndex i).symm
  rw [pulse_label]
  refine (namedHit_after_reindex q π (graftSelectedEdge p w.1.2 w.2) false j).trans ?_
  exact (namedHit_assembled q _ false j).trans
    (congrArg₂ (fun x y : Bool=>x&&y) (graft_kept_warning p w.1.2 w.2 ⟨false,j,false⟩)
      (graft_kept_warning p w.1.2 w.2 ⟨false,j,true⟩))

theorem grow_row_same (w : LiteralEdgeWorld) (i : Slot w.1.1)
    (j : Fin (sizes w.1.1 false)) :
    (variablePortBare true (i.succAbove j).val (grow w i).1).2 = row w.1.1 ⟨false,j⟩ := by
  refine (rawClauseAt_owner (grow w i).1.1 (i.succAbove j)).trans ?_
  let p := (recoverDeletedInput w.1).1
  change @Fin.lastCases _ (fun _ => WholeClauseHalf) w.1.2 p.1.2
    ((moveLastIndex i).symm (i.succAbove j)) = _
  rw [inverseMoveLast_kept]
  exact @Fin.lastCases_castSucc p.1.1 (fun _ => WholeClauseHalf) w.1.2 p.1.2 j

theorem grow_row_other (w : LiteralEdgeWorld) (i : Slot w.1.1)
    (j : Fin (sizes w.1.1 true)) :
    (variablePortBare false j.val (grow w i).1).2 = row w.1.1 ⟨true,j⟩ :=
  rawClauseAt_owner (grow w i).1.2 j

#print axioms grow_row_same
#print axioms grow_hit_same
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

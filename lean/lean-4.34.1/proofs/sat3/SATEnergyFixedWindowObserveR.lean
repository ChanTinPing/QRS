module

public import SATEnergyFixedWindowScoreR
@[expose] public section

/-! The root stream and every child stream of the oriented read. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

theorem entrance_bare : ∀ᵐ w ∂rootedClauseWarningLaw,
    appendedOppositeEdgeBare (recoverDeletedInput w.1) = w.1 := by
  have he : ∀ᵐ p ∂clauseBareLaw, appendedOppositeEdgeBare (recoverDeletedInput p) = p := by
    have ht := appendedOppositeEdgeBare_preserving
    rw [← ht.map_eq]
    refine (ae_map_iff ht.measurable.aemeasurable
      ((ht.measurable.comp recoverDeletedInput_measurable).eq measurable_id).setOf).mpr ?_
    exact Eventually.of_forall (fun x => congrArg appendedOppositeEdgeBare
      (recoverDeletedInput_of_append x))
  have hh : MeasurePreserving Prod.fst rootedClauseWarningLaw clauseBareLaw :=
    ⟨measurable_fst,rootedClauseBare_preserved⟩
  exact hh.quasiMeasurePreserving.ae he

theorem entrance_flag {w : LiteralEdgeWorld} (hw : sceneMatches w)
    (he : appendedOppositeEdgeBare (recoverDeletedInput w.1) = w.1) (i : Slot w.1.1) :
    vFlag true i.val (grow w i) = flag (w,true) := by
  let p := (recoverDeletedInput w.1).1
  refine Prod.ext rfl (Prod.ext ((restoredVariablePortBare p.1.1 (p.1.2,p.2) w.1.2 i).trans he)
    (Prod.ext ?_ (grow_hit w i)))
  have hr : matchedHalfCondition (w.1.1,w.2.1) := hw.2 0
  refine (grow_out hw i false i.val).trans ?_
  apply Bool.eq_iff_iff.mpr
  let u := fun n : ℕ => (w.1.1,(w.2.1 n).2)
  change decide (upwardHitFrom u [] true)=true ↔ rootWarning w.2.1=true
  rw [decide_eq_true_eq,pulse_root hr]
  exact hit_iff (p:=w.1.1) (r:=u) rfl true

theorem entranceR (s : Bool) (v : RootVariableWorld) (i : Fin v.1.1.1) :
    streamR s v (addrR s v i.val) = flagView (s,(vFlag true i.val v).2) := by
  apply Subtype.ext
  funext d
  cases s
  · exact namedR_l false d v i
  · exact namedR_r true d v i

theorem observe_entry (s : Bool) {w : LiteralEdgeWorld} (hw : sceneMatches w)
    (he : appendedOppositeEdgeBare (recoverDeletedInput w.1) = w.1) (i : Slot w.1.1) :
    streamR s (grow w i) (addrR s (grow w i) i.val) = view s w := by
  refine (entranceR s (grow w i) i).trans ?_
  rw [entrance_flag hw he i]
  rfl

def position {p : WholeHalf} (i : Slot p) : PhysicalClauseIndex p → ℕ
  | ⟨false,j⟩ => (i.succAbove j).val
  | ⟨true,j⟩ => j.val

def outFlag (s : Bool) (w : LiteralEdgeWorld) (i : Slot w.1.1)
    (c : PhysicalClauseIndex w.1.1) : Cavity.Flag :=
  (shade s c.1,(vFlag (!c.1) (position i c) (grow w i)).2)

theorem observe_child (s : Bool) (w : LiteralEdgeWorld) (i : Slot w.1.1)
    (c : PhysicalClauseIndex w.1.1) :
    streamR s (grow w i) (slotV s w.1.1 i c) = flagView (outFlag s w i c) := by
  apply Subtype.ext
  funext d
  rcases c with ⟨a,j⟩
  dsimp only [slotV, addr]
  cases a
  · rw [Order.palm_same (N:=sizes w.1.1) (!s) i j]
    cases s
    · exact namedR_l false d (grow w i) (i.succAbove j)
    · exact namedR_r true d (grow w i) (i.succAbove j)
  · rw [Order.palm_other (N:=sizes w.1.1) (!s) i j]
    cases s
    · exact namedR_r false d (grow w i) j
    · exact namedR_l true d (grow w i) j

#print axioms observe_child
#print axioms observe_entry
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

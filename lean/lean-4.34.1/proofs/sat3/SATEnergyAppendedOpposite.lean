module

public import SATEnergyActualKeptBranch
public import SATEnergyActualSelectedStar
@[expose] public section

/-!
# An appended physical clause, with all retained address names fixed

Use the same actual kept child histories, in the same slots and with
the same labels. Exactly one opposite-sign child clause is appended;
its deletion never renames any of the other physical branches. This
is the form needed before Poisson reordering.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def appendOpposite (p : WholeStar) (e : WholeClauseHalf) : WholeStar :=
  (⟨p.1.1+1,Fin.lastCases e p.1.2⟩,p.2)

theorem gatherStar_kept_count (p : WholeStar) (e : WholeClauseHalf) (s : Bool) :
    (actualArm (gatherStar (appendOpposite p e)) s).1 =
      (actualArm (gatherStar p) s).1 + if s then 1 else 0 := by
  cases s <;> rfl

def extendKeptChild (p : WholeStar) (e : WholeClauseHalf) (c : PhysicalChildIndex (gatherStar p)) :
    PhysicalChildIndex (gatherStar (appendOpposite p e)) :=
  ⟨c.1,⟨c.2.1.val,c.2.1.isLt.trans_le (by rw [gatherStar_kept_count]; exact Nat.le_add_right ..)⟩,c.2.2⟩

@[simp] theorem extendKeptChild_address (p : WholeStar) (e : WholeClauseHalf)
    (c : PhysicalChildIndex (gatherStar p)) :
    physicalChildAddress (gatherStar (appendOpposite p e)) (extendKeptChild p e c) =
      physicalChildAddress (gatherStar p) c := rfl

theorem appendOpposite_same_child (p : WholeStar) (e : WholeClauseHalf) (a : HalfAddress)
    (h : a.2.1 < (actualArm (gatherStar p) a.1).1) :
    wholeChild a (gatherStar (appendOpposite p e)) = wholeChild a (gatherStar p) := by
  rcases a with ⟨s,j,b⟩
  cases s
  · have hj : j < p.2.1 := h
    rw [wholeChild_recovers (appendOpposite p e) (false,j,b) hj,
      wholeChild_recovers p (false,j,b) hj]
    rfl
  · have hj : j < p.1.1 := h
    rw [wholeChild_recovers (appendOpposite p e) (true,j,b) (Nat.lt_succ_of_lt hj),
      wholeChild_recovers p (true,j,b) hj]
    have he : (⟨j,Nat.lt_succ_of_lt hj⟩ : Fin (p.1.1+1)) = (⟨j,hj⟩ : Fin p.1.1).castSucc :=
      Fin.ext rfl
    change (if b then (@Fin.lastCases p.1.1 (fun _ => WholeClauseHalf) e p.1.2 ⟨j,Nat.lt_succ_of_lt hj⟩).2 else
      (@Fin.lastCases p.1.1 (fun _ => WholeClauseHalf) e p.1.2 ⟨j,Nat.lt_succ_of_lt hj⟩).1) =
        (if b then (p.1.2 ⟨j,hj⟩).2 else (p.1.2 ⟨j,hj⟩).1)
    rw [he,Fin.lastCases_castSucc]

def restrictKeptReports (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) : ChildHistoryFamily (gatherStar p) :=
  fun c => r (extendKeptChild p e c)

theorem appendOpposite_kept_safe (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) (s : Bool)
    (hs : rootArmCodesSafe (gatherStar (appendOpposite p e)) s (childCodesAt _ 0 r)) :
    rootArmCodesSafe (gatherStar p) s (childCodesAt _ 0 (restrictKeptReports p e r)) := by
  intro j
  let k : Fin (actualArm (gatherStar (appendOpposite p e)) s).1 :=
    (extendKeptChild p e ⟨s,j,false⟩).2.1
  exact hs k

theorem assembledRoot_read (p : WholeHalf) (r : ChildHistoryFamily p) :
    warningRead (assembledHalf p r) [] = assembledWarning p (childCodesAt p 0 r) := by
  unfold warningRead
  change decide ([] ∈ (if assembledWarning p (childCodesAt p 0 r) then {[]} else ∅ : TrueAddressCode)) = _
  cases assembledWarning p (childCodesAt p 0 r) <;> simp

theorem assembledRoot_safe (p : WholeHalf) (r : ChildHistoryFamily p) (s : Bool) :
    completeLocalSafe (assembledHalf p r) [] s ↔ rootArmCodesSafe p s (childCodesAt p 0 r) := by
  unfold completeLocalSafe
  have hread (j : ℕ) (hj : j < (actualArm p s).1) (b : Bool) :
      warningRead (assembledHalf p r) [(s,j,b)] = true ↔
        [] ∈ childCodesAt p 0 r ⟨s,⟨j,hj⟩,b⟩ := by
    rw [show [(s,j,b)] = physicalChildAddress p ⟨s,⟨j,hj⟩,b⟩ :: [] from rfl,
      assembledHalf_warning_child]
    simp only [warningRead,List.length_nil,decide_eq_true_eq,childCodesAt,finiteWarningRead]
  constructor
  · intro h j
    simpa only [List.nil_append, hread j.val j.isLt false,hread j.val j.isLt true] using h j.val j.isLt
  · intro h j hj
    simpa only [List.nil_append, hread j hj false,hread j hj true] using h ⟨j,hj⟩

theorem assembledRoot_legal (p : WholeHalf) (r : ChildHistoryFamily p)
    (h : rootCodesCompatible p (childCodesAt p 0 r)) :
    completeLocalLegal (assembledHalf p r) [] := by
  rw [completeLocalLegal,assembledRoot_read,assembledRoot_safe,assembledRoot_safe]
  exact ⟨by simp only [assembledWarning,decide_eq_true_eq],h⟩

abbrev starClockWorld (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels) :
    RootClockWorld :=
  isolateClockHalf i (p,assembledHalf p r,Z)

theorem starClockWorld_soft (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels) :
    trueSoft (starClockWorld i p r Z) none i ↔
      rootArmCodesSafe p true (childCodesAt p 0 r) ∧ rootArmCodesSafe p false (childCodesAt p 0 r) := by
  let w := starClockWorld i p r Z
  change sceneHardMark w.1 (i,[]) = none ↔ _
  have hm : tripleMarkAt w.1.2 i = assembledHalf p r := by
    unfold w starClockWorld
    rw [isolateClockHalf_marked,ite_eq_left rfl]
  have hi : ¬sceneIncoming w.1 (i,[]) := by
    simpa [w,starClockWorld,sceneIncoming,receivedWarning] using
      isolateClockHalf_no_root_hit i (p,assembledHalf p r,Z)
  unfold sceneHardMark upwardHitFrom
  rw [hm,assembledRoot_read]
  by_cases ht : rootArmCodesSafe p true (childCodesAt p 0 r) <;>
    by_cases hf : rootArmCodesSafe p false (childCodesAt p 0 r) <;>
    simp [assembledWarning,ht,hf,hi,assembledRoot_safe]

#print axioms appendOpposite_same_child
#print axioms starClockWorld_soft
end Response.SATModel.EnergyBridge

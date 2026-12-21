module

public import SATEnergyAppendedOpposite
@[expose] public section

/-!
# The actual deleted-occurrence soft clock does not adopt earlier

The off-path scene is constructed from the same realized child reports
and all site labels. No undisclosed state is resampled. Appending one
opposite occurrence can only add that clause's stream at the root, as
long as the full root is soft.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

theorem starClockWorld_own_bare (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels) :
    tripleBareAt (starClockWorld i p r Z).1.1 i = p :=
  isolateClockHalf_bare i (p,assembledHalf p r,Z)

theorem starClockWorld_own_marks (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels) :
    tripleMarkAt (starClockWorld i p r Z).1.2 i = assembledHalf p r := by
  unfold starClockWorld
  rw [isolateClockHalf_marked,ite_eq_left rfl]

theorem appended_kept_named (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) (Z : HalfClockLabels)
    (i : Fin 3) (s : Bool) (n : ℕ) (hn : n < (actualArm (gatherStar p) s).1) (b : Bool) :
    KeptNamedBranch (starClockWorld i _ r Z)
      (starClockWorld i _ (restrictKeptReports p e r) Z) i (s,n,b) := by
  constructor
  · rw [starClockWorld_own_bare,starClockWorld_own_bare]
    exact appendOpposite_same_child p e (s,n,b) hn
  · rw [starClockWorld_own_marks,starClockWorld_own_bare]; rfl
  · rw [starClockWorld_own_marks,starClockWorld_own_bare]; rfl
  · intro l
    let c : PhysicalChildIndex (gatherStar p) := ⟨s,⟨n,hn⟩,b⟩
    rw [starClockWorld_own_marks,starClockWorld_own_marks]
    change warningRead (assembledHalf _ r) (physicalChildAddress _ (extendKeptChild p e c) :: l) =
      warningRead (assembledHalf _ (restrictKeptReports p e r)) (physicalChildAddress _ c :: l)
    rw [assembledHalf_warning_child,assembledHalf_warning_child]
    rfl
  · intro l
    simp only [starClockWorld,isolateClockHalf,ite_true]
  · intro l
    simp only [starClockWorld,isolateClockHalf,ite_true]
  · rw [starClockWorld_own_bare,gatherStar_kept_count]
    exact hn.trans_le (Nat.le_add_right ..)
  · rwa [starClockWorld_own_bare]

theorem actualDeletedSoftClock (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) (Z : HalfClockLabels)
    (i : Fin 3) (L : ℕ) (hs : trueSoft (starClockWorld i _ r Z) none i) :
    trueSoft (starClockWorld i _ (restrictKeptReports p e r) Z) none i ∧
      isolatedClock i L (gatherStar (appendOpposite p e),assembledHalf _ r,Z) ≤
      isolatedClock i L (gatherStar p,assembledHalf _ (restrictKeptReports p e r),Z) := by
  let w := starClockWorld i _ r Z
  let z := starClockWorld i _ (restrictKeptReports p e r) Z
  have hsafe := (starClockWorld_soft i _ r Z).mp hs
  have hkeepTrue := appendOpposite_kept_safe p e r true hsafe.1
  have hkeepFalse := appendOpposite_kept_safe p e r false hsafe.2
  have hsoft : trueSoft z none i := (starClockWorld_soft i _ _ Z).mpr ⟨hkeepTrue,hkeepFalse⟩
  refine ⟨hsoft,?_⟩
  change firstClock L (trueCavityReq w (actualClockHistory w L) none i) ≤
    firstClock L (trueCavityReq z (actualClockHistory z L) none i)
  refine rootClock_mono_of_retained (w:=w) (z:=z) (i:=i) rfl ?_ L
  intro s n hn m t htm
  have ht : n < (actualArm (gatherStar p) s).1 := by
    change rootVariableExists z.1.1 (i,[]) ∧
      n < (actualArm (walkHalves (tripleBareAt z.1.1 i) []) s).1 at hn
    simpa only [walkHalves,starClockWorld_own_bare,z] using hn.2
  have hwLegal : completeLocalLegal (tripleMarkAt w.1.2 i) [] := by
    unfold w
    rw [starClockWorld_own_marks]
    exact assembledRoot_legal _ r (Or.inl hsafe.1)
  have hzLegal : completeLocalLegal (tripleMarkAt z.1.2 i) [] := by
    unfold z
    rw [starClockWorld_own_marks]
    exact assembledRoot_legal _ _ (Or.inl hkeepTrue)
  exact (actualKeptRootClause_stream hs hsoft hwLegal hzLegal
    (appended_kept_named p e r Z i s n ht) m t htm).symm

#print axioms appended_kept_named
#print axioms actualDeletedSoftClock
end Response.SATModel.EnergyBridge

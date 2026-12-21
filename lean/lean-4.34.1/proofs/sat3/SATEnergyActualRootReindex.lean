module

public import SATEnergyActualRootTrace
@[expose] public section

/-!
# Relabeling a complete signed child list does not change the soft root trace

The comparison only matches actual children in each of the two lists:
a mere enumeration change neither changes the selected soft status
nor any direction of the root requests. No time-history invariance
outside the root is asserted or needed.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

structure RootSlotReindex
    (p q : WholeHalf) (r : ChildHistoryFamily p) (k : ChildHistoryFamily q) (Z W : HalfClockLabels) where
  idx : ∀ s : Bool,Fin (actualArm p s).1 ≃ Fin (actualArm q s).1
  own : ∀ t,(Z.1 [] t).1 = (W.1 [] t).1
  same : ∀ s j b, actualChildInput p r Z (starChildAt p s j b) =
    actualChildInput q k W (starChildAt q s (idx s j) b)

namespace RootSlotReindex
variable {p q : WholeHalf} {r : ChildHistoryFamily p} {k : ChildHistoryFamily q}
    {Z W : HalfClockLabels} (R : RootSlotReindex p q r k Z W)
include R

theorem armSafe (s : Bool) : rootArmCodesSafe p s (childCodesAt p 0 r) ↔
      rootArmCodesSafe q s (childCodesAt q 0 k) := by
  have h (j : Fin (actualArm p s).1) (b : Bool) :
      childCodesAt p 0 r ⟨s,j,b⟩ = childCodesAt q 0 k ⟨s,R.idx s j,b⟩ :=
    congrArg (fun x : MarkAndLabels => (x.1 0).2) (R.same s j b)
  unfold rootArmCodesSafe
  constructor
  · intro hx j
    obtain ⟨i,rfl⟩ := (R.idx s).surjective j
    rw [← h i false,← h i true]
    exact hx i
  · intro hx j
    rw [h j false,h j true]
    exact hx (R.idx s j)

theorem soft (i : Fin 3) : trueSoft (starClockWorld i p r Z) none i ↔
    trueSoft (starClockWorld i q k W) none i := by
  rw [starClockWorld_soft,starClockWorld_soft,R.armSafe true,R.armSafe false]

theorem directTrace (i : Fin 3) : directRootTrace p r Z i = directRootTrace q k W i := by
  funext t b
  unfold directRootTrace
  rw [R.own t]
  congr 1
  apply propext
  constructor
  · rintro ⟨j,d,hG,hB⟩
    exact ⟨R.idx (!b) j,d,R.same _ _ _ ▸ hG,R.same _ _ _ ▸ hB⟩
  · rintro ⟨j,d,hG,hB⟩
    obtain ⟨u,rfl⟩ := (R.idx (!b)).surjective j
    exact ⟨u,d,(R.same _ _ _).symm ▸ hG,(R.same _ _ _).symm ▸ hB⟩

theorem actualTrace (i : Fin 3) (hs : trueSoft (starClockWorld i p r Z) none i)
    (hr : ∀ c d,(r c d).1 = indexedPhysicalHalf p c)
    (hk : ∀ c d,(k c d).1 = indexedPhysicalHalf q c) (L t : ℕ) (ht : t<L) (b : Bool) :
    trueCavityReq (starClockWorld i p r Z) (actualClockHistory (starClockWorld i p r Z) L) none i t b =
      trueCavityReq (starClockWorld i q k W) (actualClockHistory (starClockWorld i q k W) L) none i t b := by
  apply propext
  exact (actualStar_directRootTrace p r Z i hs hr L t ht b).trans
    ((by rw [R.directTrace i] : directRootTrace p r Z i t b ↔ directRootTrace q k W i t b).trans
       (actualStar_directRootTrace q k W i ((R.soft i).mp hs) hk L t ht b).symm)

theorem actualFirstClock (i : Fin 3) (hs : trueSoft (starClockWorld i p r Z) none i)
    (hr : ∀ c d,(r c d).1 = indexedPhysicalHalf p c)
    (hk : ∀ c d,(k c d).1 = indexedPhysicalHalf q c) (L : ℕ) :
    isolatedClock i L (p,assembledHalf p r,Z) = isolatedClock i L (q,assembledHalf q k,W) := by
  rw [actualStar_directFirstClock p r Z i hs hr L,actualStar_directFirstClock q k W i ((R.soft i).mp hs) hk L,
    R.directTrace i]

end RootSlotReindex

#print axioms RootSlotReindex.actualTrace
#print axioms RootSlotReindex.actualFirstClock
end Response.SATModel.EnergyBridge

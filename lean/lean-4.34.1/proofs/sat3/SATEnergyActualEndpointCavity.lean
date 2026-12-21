module

public import SATEnergyRerootEndpointClock
public import SATEnergyActualRelayCover
@[expose] public section

/-!
# The two marked-clause reads are precisely those same labeled child halves

The appended scene does not create a fresh warning realization on
re-rooting. Every exposed code, hard tag, first clock, tie label and
false-direction request is read from the genuine child at its original
physical name in the selected parent world.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def labelBelow (Z : HalfClockLabels) (a : HalfAddress) : HalfClockLabels :=
  (fun l t => Z.1 (a::l) t,fun l => Z.2 (a::l))

theorem shiftedAssembly_recovers (p : WholeHalf) (r : ChildHistoryFamily p)
    (c : PhysicalChildIndex p)
    (hb : ∀ d,(r c d).1 = indexedPhysicalHalf p c) :
    shiftedHalfHistory p (assembledHalf p r) (physicalChildAddress p c) = r c := by
  funext d
  apply Prod.ext
  · exact (hb d).symm
  · change subAddressCode (physicalChildAddress p c)
      (joinedCodes p (assembledWarning p (childCodesAt p 0 r)) (childCodesAt p d r)) = (r c d).2
    ext l
    exact (mem_subAddressCode _ _ _).trans (cons_mem_joinedCodes _ _ _ _ _)

theorem rerootStar_recovers (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (c : PhysicalChildIndex p)
    (hb : ∀ d,(r c d).1 = indexedPhysicalHalf p c) :
    rerootChildWorld (starClockWorld i p r Z) i (physicalChildAddress p c) =
      isolateClockHalf i (indexedPhysicalHalf p c,r c,labelBelow Z (physicalChildAddress p c)) := by
  unfold rerootChildWorld
  rw [starClockWorld_own_bare,starClockWorld_own_marks]
  dsimp only
  rw [shiftedAssembly_recovers p r c hb]
  simp only [starClockWorld,isolateClockHalf,labelBelow,indexedPhysicalHalf,ite_true]

theorem actualStarEndpointQuery (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (c : PhysicalChildIndex p)
    (hb : ∀ d,(r c d).1 = indexedPhysicalHalf p c)
    (hs : trueSoft (starClockWorld i p r Z) none i) (L : ℕ) :
    let w := starClockWorld i p r Z
    let a := physicalChildAddress p c
    let z := isolateClockHalf i (indexedPhysicalHalf p c,r c,labelBelow Z a)
    trueCavityReq w (actualClockHistory w L) (branchParent i a) (branchSidePort a.2.2) =
      trueCavityReq z (actualClockHistory z L) none i := by
  dsimp only
  let w := starClockWorld i p r Z
  let a := physicalChildAddress p c
  have h0 : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i := by
    unfold w
    rw [starClockWorld_own_marks,starClockWorld_own_bare]
    rfl
  have hLegal : completeLocalLegal (tripleMarkAt w.1.2 i) [] := by
    unfold w
    rw [starClockWorld_own_marks]
    exact assembledRoot_legal p r (Or.inl ((starClockWorld_soft i p r Z).mp hs).1)
  have hi := actualSoftRoot_no_childIncoming w i hs hLegal a
  have ha : a.2.1 < (actualArm (tripleBareAt w.1.1 i) a.1).1 := by
    unfold w
    rw [starClockWorld_own_bare]
    exact c.2.1.isLt
  have hq := rerootEndpointClock w i a h0 hi ha L
  rw [show rerootChildWorld w i a =
    isolateClockHalf i (indexedPhysicalHalf p c,r c,labelBelow Z a) from rerootStar_recovers i p r Z c hb] at hq
  exact hq.symm

theorem actualStarEndpointHard (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (c : PhysicalChildIndex p) (hb : ∀ d,(r c d).1 = indexedPhysicalHalf p c)
    (hs : trueSoft (starClockWorld i p r Z) none i) :
    let w := starClockWorld i p r Z
    let a := physicalChildAddress p c
    sceneHardMark w.1 (i,[a]) = isolatedHardRead i (r c) := by
  dsimp only
  let w := starClockWorld i p r Z
  let a := physicalChildAddress p c
  have h0 : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i := by
    unfold w
    rw [starClockWorld_own_marks,starClockWorld_own_bare]
    rfl
  have hLegal : completeLocalLegal (tripleMarkAt w.1.2 i) [] := by
    unfold w
    rw [starClockWorld_own_marks]
    exact assembledRoot_legal p r (Or.inl ((starClockWorld_soft i p r Z).mp hs).1)
  have hi := actualSoftRoot_no_childIncoming w i hs hLegal a
  have hm := rerootChild_hardMark w i a [] h0 hi
  rw [show rerootChildWorld w i a =
    isolateClockHalf i (indexedPhysicalHalf p c,r c,labelBelow Z a) from rerootStar_recovers i p r Z c hb] at hm
  have hb0 : bareFromHistory (r c) = indexedPhysicalHalf p c := hb 0
  change sceneHardMark (isolateClockHalf i (indexedPhysicalHalf p c,r c,labelBelow Z a)).1 (i,[]) = _ at hm
  rw [← hb0] at hm
  exact hm.symm

#print axioms shiftedAssembly_recovers
#print axioms actualStarEndpointQuery
#print axioms actualStarEndpointHard
end Response.SATModel.EnergyBridge

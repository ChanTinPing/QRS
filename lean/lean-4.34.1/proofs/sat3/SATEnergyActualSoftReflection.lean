module

public import SATEnergyActualRootTrace
@[expose] public section

/-!
# Root vacancy is invariant under swapping the two signed arm lists

Directions may change, but the union of the request streams does not.
Every child's unchanged physical report and labels are kept, and the
root's own proposal contributes by existence alone. This is the
pointwise symmetry needed to compare the actual (S) budget at (U)
and (V), without resampling any conditioned history.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

theorem swapStar_count (p : WholeStar) (s : Bool) :
    (actualArm (gatherStar p.swap) s).1 = (actualArm (gatherStar p) (!s)).1 := by
  cases s <;> rfl

def swapStarChild (p : WholeStar) (c : PhysicalChildIndex (gatherStar p.swap)) :
    PhysicalChildIndex (gatherStar p) :=
  ⟨!c.1,Fin.cast (swapStar_count p c.1) c.2.1,c.2.2⟩

theorem swapStarChild_bare (p : WholeStar) (c : PhysicalChildIndex (gatherStar p.swap)) :
    indexedPhysicalHalf (gatherStar p.swap) c = indexedPhysicalHalf (gatherStar p) (swapStarChild p c) := by
  rcases c with ⟨s,j,b⟩
  change wholeChild (s,j.val,b) (gatherStar p.swap) = wholeChild (!s,j.val,b) (gatherStar p)
  have hj := j.isLt
  cases s
  · change j.val < p.1.1 at hj
    change wholeChild (false,j.val,b) (gatherStar p.swap) = wholeChild (true,j.val,b) (gatherStar p)
    rw [wholeChild_recovers p.swap (false,j.val,b) hj,
      wholeChild_recovers p (true,j.val,b) (by exact hj)]
    rfl
  · change j.val < p.2.1 at hj
    change wholeChild (true,j.val,b) (gatherStar p.swap) = wholeChild (false,j.val,b) (gatherStar p)
    rw [wholeChild_recovers p.swap (true,j.val,b) hj,
      wholeChild_recovers p (false,j.val,b) (by exact hj)]
    rfl

def swapStarChildReports (p : WholeStar) (r : ChildHistoryFamily (gatherStar p)) :
    ChildHistoryFamily (gatherStar p.swap) := fun c => r (swapStarChild p c)

def swapRootLabelAddress : TapeAddress → TapeAddress
  | [] => []
  | (s,n,b)::l => (!s,n,b)::l

def swapRootLabels (Z : HalfClockLabels) : HalfClockLabels :=
  (fun l => Z.1 (swapRootLabelAddress l),fun l => Z.2 (swapRootLabelAddress l))

theorem swapStarArm_safe (p : WholeStar) (r : ChildHistoryFamily (gatherStar p)) (s : Bool) :
    rootArmCodesSafe (gatherStar p.swap) s (childCodesAt _ 0 (swapStarChildReports p r)) ↔
      rootArmCodesSafe (gatherStar p) (!s) (childCodesAt _ 0 r) := by
  unfold rootArmCodesSafe
  exact (Equiv.forall_congr (Fin.castOrderIso (swapStar_count p s)).toEquiv (by intro j; rfl)).symm.symm

theorem swapStarInput_exact (p : WholeStar) (r : ChildHistoryFamily (gatherStar p)) (Z : HalfClockLabels)
    (c : PhysicalChildIndex (gatherStar p.swap)) :
    actualChildInput (gatherStar p.swap) (swapStarChildReports p r) (swapRootLabels Z) c =
      actualChildInput (gatherStar p) r Z (swapStarChild p c) := rfl

def directRootRelay (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (i : Fin 3) (t : ℕ) (s : Bool) : Prop :=
  ∃ j : Fin (actualArm p s).1,∃ d,
    actualChildInput p r Z (starChildAt p s j d) ∈ actualAskEvent i t false ∧
    actualChildInput p r Z (starChildAt p s j (!d)) ∈ actualBootFalseEvent i t

theorem swapStar_relay (p : WholeStar) (r : ChildHistoryFamily (gatherStar p)) (Z : HalfClockLabels)
    (i : Fin 3) (t : ℕ) (s : Bool) :
    directRootRelay (gatherStar p.swap) (swapStarChildReports p r) (swapRootLabels Z) i t s ↔
      directRootRelay (gatherStar p) r Z i t (!s) := by
  unfold directRootRelay
  constructor
  · rintro ⟨j,b,hj,hb⟩
    rw [swapStarInput_exact] at hj hb
    exact ⟨Fin.cast (swapStar_count p s) j,b,hj,hb⟩
  · rintro ⟨j,b,hj,hb⟩
    let k := Fin.cast (swapStar_count p s).symm j
    have he : Fin.cast (swapStar_count p s) k = j := Fin.ext rfl
    refine ⟨k,b,?_,?_⟩
    · rw [swapStarInput_exact]
      change actualChildInput (gatherStar p) r Z
        (starChildAt (gatherStar p) (!s) (Fin.cast (swapStar_count p s) k) b) ∈ _
      rwa [he]
    · rw [swapStarInput_exact]
      change actualChildInput (gatherStar p) r Z
        (starChildAt (gatherStar p) (!s) (Fin.cast (swapStar_count p s) k) (!b)) ∈ _
      rwa [he]

theorem swapStar_hasRequest (p : WholeStar) (r : ChildHistoryFamily (gatherStar p)) (Z : HalfClockLabels)
    (i : Fin 3) (t : ℕ) :
    HasRequest (directRootTrace (gatherStar p.swap) (swapStarChildReports p r) (swapRootLabels Z) i) t ↔
      HasRequest (directRootTrace (gatherStar p) r Z i) t := by
  let R := directRootRelay (gatherStar p) r Z i t
  let S := directRootRelay (gatherStar p.swap) (swapStarChildReports p r) (swapRootLabels Z) i t
  have hR1 : S true ↔ R false := swapStar_relay p r Z i t true
  have hR0 : S false ↔ R true := swapStar_relay p r Z i t false
  change (((Z.1 [] t).1 = some false ∨ S true) ∨ ((Z.1 [] t).1 = some true ∨ S false)) ↔
    (((Z.1 [] t).1 = some false ∨ R true) ∨ ((Z.1 [] t).1 = some true ∨ R false))
  rw [hR1,hR0]
  tauto

theorem firstClock_by_union (L : ℕ) (p q : BinaryRequests)
    (h : ∀ t,HasRequest p t ↔ HasRequest q t) : firstClock L p = firstClock L q := by
  have he : HasRequest p = HasRequest q := funext (fun t => propext (h t))
  unfold firstClock
  rw [he]

theorem swapPhysicalVacancy_clock (p : WholeStar) (r : ChildHistoryFamily (gatherStar p))
    (Z : HalfClockLabels) (i : Fin 3) (L : ℕ)
    (hs : trueSoft (starClockWorld i _ r Z) none i)
    (hb : ∀ c d,(r c d).1 = indexedPhysicalHalf (gatherStar p) c) :
    let q := gatherStar p.swap
    let rr := swapStarChildReports p r
    let ZZ := swapRootLabels Z
    trueSoft (starClockWorld i q rr ZZ) none i ∧
      isolatedClock i L (q,assembledHalf q rr,ZZ) = isolatedClock i L (gatherStar p,assembledHalf _ r,Z) := by
  dsimp only
  have he := (starClockWorld_soft i _ r Z).mp hs
  have hs' : trueSoft (starClockWorld i _ (swapStarChildReports p r) (swapRootLabels Z)) none i :=
    (starClockWorld_soft i _ _ _).mpr ⟨(swapStarArm_safe p r true).mpr he.2,
      (swapStarArm_safe p r false).mpr he.1⟩
  have hb' (c : PhysicalChildIndex (gatherStar p.swap)) (d : ℕ) :
      (swapStarChildReports p r c d).1 = indexedPhysicalHalf (gatherStar p.swap) c :=
    (hb (swapStarChild p c) d).trans (swapStarChild_bare p c).symm
  refine ⟨hs',?_⟩
  rw [actualStar_directFirstClock _ _ _ i hs' hb' L,actualStar_directFirstClock _ _ _ i hs hb L]
  exact firstClock_by_union _ _ _ (swapStar_hasRequest p r Z i)

#print axioms swapPhysicalVacancy_clock
end Response.SATModel.EnergyBridge

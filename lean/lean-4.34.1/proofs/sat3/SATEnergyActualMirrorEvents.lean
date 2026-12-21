module

public import SATEnergyActualMirrorLabels
public import SATEnergyActualNorthCalibration
@[expose] public section

/-!
# Reflection of the actual two request directions on a fixed history

The signed arm exchange moves the literal streams, and a separate
fair root-proposal involution reverses only the parent's own proposal.
This leaves the first-adoption clock invariant on the same history.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

theorem childInput_flipOwn (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (c : PhysicalChildIndex p) :
    actualChildInput p r (flipOwnProposal Z) c = actualChildInput p r Z c := by
  change (r c,labelBelow (flipOwnProposal Z) (physicalChildAddress p c)) =
    (r c,labelBelow Z (physicalChildAddress p c))
  congr 1

theorem relay_flipOwn (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (i : Fin 3) (t : ℕ) (s : Bool) :
    directRootRelay p r (flipOwnProposal Z) i t s ↔ directRootRelay p r Z i t s := by
  unfold directRootRelay
  simp_rw [childInput_flipOwn]

theorem direction_reflect (p : WholeStar) (r : ChildHistoryFamily (gatherStar p)) (Z : HalfClockLabels)
    (i : Fin 3) (t : ℕ) (b : Bool) :
    directRootTrace (gatherStar p.swap) (swapStarChildReports p r) (flipOwnProposal (swapRootLabels Z)) i t b ↔
      directRootTrace (gatherStar p) r Z i t (!b) := by
  change (((flipOwnProposal (swapRootLabels Z)).1 [] t).1 = some b ∨
      directRootRelay (gatherStar p.swap) (swapStarChildReports p r) (flipOwnProposal (swapRootLabels Z)) i t (!b)) ↔
    ((Z.1 [] t).1 = some (!b) ∨ directRootRelay (gatherStar p) r Z i t (!(!b)))
  rw [relay_flipOwn,swapStar_relay,flipOwnProposal_at_root]
  change (((Z.1 [] t).1.map (!·)) = some b ∨ _) ↔ _
  apply or_congr_left
  cases h : (Z.1 [] t).1 with
  | none => simp
  | some b' => cases b <;> cases b' <;> decide

def rawDirectionEvent (p : WholeHalf) (i : Fin 3) (t : ℕ) (b : Bool) :
    Set (ChildHistoryFamily p × HalfClockLabels) :=
  (withStarLabels (Z:=HalfClockLabels) p ⁻¹' actualAskEvent i t b) ∩
    (keptChildHistories p ×ˢ (Set.univ : Set HalfClockLabels))

theorem rawDirectionEvent_measurable (p : WholeHalf) (i : Fin 3) (t : ℕ) (b : Bool) :
    MeasurableSet (rawDirectionEvent p i t b) :=
  ((actualAskEvent_measurable i t b).preimage (withStarLabels_measurable p)).inter
    ((keptChildHistories_measurable p).prod MeasurableSet.univ)

theorem rawDirectionEvent_read (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (i : Fin 3) (t : ℕ) (b : Bool) (hb : ∀ c d,(r c d).1=indexedPhysicalHalf p c) :
    (r,Z) ∈ rawDirectionEvent p i t b ↔
      (trueSoft (starClockWorld i p r Z) none i ∧
        firstClock t (directRootTrace p r Z i)=t ∧ directRootTrace p r Z i t b) ∧
      r ∈ keptChildHistories p := by
  have hs : (assembledHalf p r,Z) ∈ actualVacancyEvent i t ↔
      trueSoft (starClockWorld i p r Z) none i ∧ isolatedClock i t (p,assembledHalf p r,Z)=t := by
    change (isolatedHardRead i (assembledHalf p r)=none ∧ _) ↔
      (isolatedHard i (buildIsolatedHalf (assembledHalf p r,Z))=none ∧ _)
    rw [isolatedHard_matches]
    rfl
  change ((((assembledHalf p r,Z) ∈ actualVacancyEvent i t ∧ _) ∧
      r ∈ keptChildHistories p ∧ Z ∈ (Set.univ : Set HalfClockLabels))) ↔ _
  rw [hs]
  simp only [Set.mem_univ,and_true,and_assoc]
  apply and_congr_right
  intro hh
  rw [actualStar_directFirstClock p r Z i hh hb t]
  have h := actualStar_directRootTrace p r Z i hh hb (t+1) t (Nat.lt_succ_self t) b
  exact and_congr Iff.rfl (and_congr h Iff.rfl)

theorem reflectedRawDirection_membership (p : WholeStar) (r : ChildHistoryFamily (gatherStar p))
    (Z : HalfClockLabels) (i : Fin 3) (t : ℕ) (b : Bool)
    (hb : ∀ c d,(r c d).1 = indexedPhysicalHalf (gatherStar p) c) :
    (swapStarChildReports p r,flipOwnProposal (swapRootLabels Z)) ∈ rawDirectionEvent (gatherStar p.swap) i t b ↔
      (r,Z) ∈ rawDirectionEvent (gatherStar p) i t (!b) := by
  let q := gatherStar p.swap
  let rr := swapStarChildReports p r
  let ZZ := flipOwnProposal (swapRootLabels Z)
  have hr (c : PhysicalChildIndex q) (d : ℕ) : (rr c d).1 = indexedPhysicalHalf q c :=
    (hb (swapStarChild p c) d).trans (swapStarChild_bare p c).symm
  have ht : trueSoft (starClockWorld i q rr ZZ) none i ↔
      trueSoft (starClockWorld i (gatherStar p) r Z) none i := by
    rw [starClockWorld_soft,starClockWorld_soft,swapStarArm_safe p r true,swapStarArm_safe p r false]
    exact and_comm
  have hclock : firstClock t (directRootTrace q rr ZZ i) =
      firstClock t (directRootTrace (gatherStar p) r Z i) := by
    apply firstClock_by_union
    intro k
    change (directRootTrace q rr ZZ i k false ∨ directRootTrace q rr ZZ i k true) ↔
      (directRootTrace (gatherStar p) r Z i k false ∨ directRootTrace (gatherStar p) r Z i k true)
    rw [direction_reflect p r Z i k false,direction_reflect p r Z i k true]
    exact or_comm
  have hk : rr ∈ keptChildHistories q ↔ r ∈ keptChildHistories (gatherStar p) := by
    change (_ ∨ _) ↔ (_ ∨ _)
    rw [swapStarArm_safe p r true,swapStarArm_safe p r false]
    exact or_comm
  rw [rawDirectionEvent_read _ _ _ _ _ _ hr,rawDirectionEvent_read _ _ _ _ _ _ hb,ht,hclock,hk,
    direction_reflect p r Z i t b]

theorem reflectedRawDirection_mass (δ : UnitInterval) (i : Fin 3) (t : ℕ) (b : Bool) (p : WholeStar)
    (h : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf (gatherStar p) c),∀ d,
      (r d).1=indexedPhysicalHalf (gatherStar p) c) :
    ((rawChildHistories (gatherStar p.swap)).prod (isolatedLabelLaw δ))
      (rawDirectionEvent (gatherStar p.swap) i t b) =
    ((rawChildHistories (gatherStar p)).prod (isolatedLabelLaw δ))
      (rawDirectionEvent (gatherStar p) i t (!b)) := by
  have hm := measurePreserving_pair (swapStarChildReports_law p)
    ((flipOwnProposal_law δ).comp (swapRootLabels_law δ))
  rw [← hm.map_eq,Measure.map_apply hm.measurable (rawDirectionEvent_measurable _ _ _ _)]
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (trueRawChildren_all_windows _ h)] with x hx
  exact reflectedRawDirection_membership p x.1 x.2 i t b hx

#print axioms reflectedRawDirection_mass
end Response.SATModel.EnergyBridge

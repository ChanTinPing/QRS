module

public import ERReportStageRoot
public import ERReportRealizedOrbit
@[expose] public section

/-! Compute the corrected cut stock from the *literal* buffered
stage and the actually nominated physical sibling addresses. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {Z Y A S : Type} [Fintype Z] [Fintype A] [Fintype S]
    {rev : A → A} {m h H t : ℕ}

omit [Fintype A] in
theorem reindex_slot_count {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (w : J → A) (a : A) : slotCount (w ∘ e) a = slotCount w a := by
  unfold slotCount
  exact Fintype.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)

variable (B : SingleStage rev Z Y S m h H) (R : Finset S) (r : S) (hr : r ∈ R)
  (e : Fin t ≃ SiblingSlots R r)

def actualStageOffset (z : Z) : List (RequestOrbit rev) :=
  List.ofFn (orbitOf rev ∘ attachedWord R r (B.words z) ∘ e)

def actualStageCount (z : B.Prefix) : Counts (RequestOrbit rev) :=
  requestCensus rev z.val.2 - vector (actualStageOffset B R r e z.val.1)

def actualStageStock (z : Z) (c : Counts (RequestOrbit rev)) (a : A) : ℕ :=
  slotCount (keptWord R (B.words z)) a -
    (orbitDemand rev c a + demand rev (attachedWord R r (B.words z)) a)

theorem actualStageOffset_length (z : Z) : (actualStageOffset B R r e z).length = t :=
  List.length_ofFn

theorem actual_off_demand (z : Z) (a : A) :
    orbitDemand rev (vector (actualStageOffset B R r e z)) a =
      slotCount (attachedWord R r (B.words z)) a +
        demand rev (attachedWord R r (B.words z)) a := by
  unfold actualStageOffset
  rw [show orbitOf rev ∘ attachedWord R r (B.words z) ∘ e =
    orbitOf rev ∘ (attachedWord R r (B.words z) ∘ e) from rfl,outward_charge]
  rw [direct_demand,direct_demand,reindex_slot_count e]
  exact congrArg (fun x : ℕ => slotCount (attachedWord R r (B.words z)) a + x)
    (reindex_slot_count e (rev ∘ attachedWord R r (B.words z)) a)

omit [Fintype A] in
include hr in
theorem physical_stock_split (w : S → A) (a : A) :
    slotCount w a = slotCount (keptWord R w) a + slotCount (attachedWord R r w) a +
      slotCount (nominatedWord r w) a := by
  let u' := Sum.elim (Sum.elim (keptWord R w) (attachedWord R r w)) (nominatedWord r w)
  have e' : w ∘ splitPhysical R r hr = u' := by
    funext x
    rcases x with ((s|i)|j) <;> rfl
  rw [← reindex_slot_count (splitPhysical R r hr) w a,e']
  exact (slotCount_sum _ _ _).trans (by rw [slotCount_sum])

include hr in
set_option maxHeartbeats 650000 in
/-- On the literal original stage's own buffered prefixes, room is
automatic if its buffer is at least one address. The one additional
condition is a demand floor to rule out clipped orbit subtraction.
The removed offset is computed using only the nominated actual word. -/
theorem actual_stage_stock_and_pool (buffer : 1 ≤ h) (z : B.Prefix)
    (demandFloor : ∀ a, 2*t ≤ orbitDemand rev (requestCensus rev z.val.2) a) :
    (sewBlank B.hr (B.canonicalPrefix z)).stock =
      pinnedStock (actualStageStock B R r z.val.1 (actualStageCount B R r e z))
        (nominatedWord r (B.words z.val.1)) ∧
    Nonempty (Pool rev (keptWord R (B.words z.val.1)) (fun a =>
      demand rev (attachedWord R r (B.words z.val.1)) a +
        actualStageStock B R r z.val.1 (actualStageCount B R r e z) a)) := by
  let c := actualStageCount B R r e z
  let off := actualStageOffset B R r e z.val.1
  let w := B.words z.val.1
  have enough : vector off ≤ requestCensus rev z.val.2 :=
    demand_floor_no_clipping rev B.hr _ off (by
      rw [show off.length = t from actualStageOffset_length B R r e z.val.1]
      exact demandFloor)
  have balance : requestCensus rev z.val.2 = c + vector off := by
    funext a
    exact (Nat.sub_add_cancel (enough a)).symm
  have hbuffer (a : A) :
      orbitDemand rev (requestCensus rev z.val.2) a + h ≤ slotCount w a := by
    have k := B.buffer z.val z.property a
    rw [all_slots_blank, ← orbitDemand_actual_list rev B.hr z.val.2] at k
    exact k
  have offEq (a : A) : orbitDemand rev (vector off) a =
      slotCount (attachedWord R r w) a + demand rev (attachedWord R r w) a :=
    actual_off_demand B R r e z.val.1 a
  have rootOne (a : A) : slotCount (nominatedWord r w) a ≤ 1 :=
    (Fintype.card_subtype_le _).trans_eq Fintype.card_unit
  have room (a : A) : orbitDemand rev c a + demand rev (attachedWord R r w) a ≤
      slotCount (keptWord R w) a := by
    have p := hbuffer a
    rw [balance,orbitDemand_add,offEq a,physical_stock_split R r hr w a] at p
    have h₁ := rootOne a
    omega
  constructor
  · funext a
    have p := (Pairing.blank rev w).sew_stock (B.canonicalPrefix z) B.hr a
    change demand rev (asks rev z.val.2) a + (sewBlank B.hr (B.canonicalPrefix z)).stock a =
      (Pairing.blank rev w).stock a at p
    rw [all_slots_blank,← orbitDemand_actual_list rev B.hr z.val.2] at p
    change orbitDemand rev (requestCensus rev z.val.2) a + _ = _ at p
    rw [balance,orbitDemand_add,offEq a,physical_stock_split R r hr w a] at p
    change (sewBlank B.hr (B.canonicalPrefix z)).stock a =
      (slotCount (keptWord R w) a - (orbitDemand rev c a+demand rev (attachedWord R r w) a)) +
        slotCount (nominatedWord r w) a
    have r₁ := room a
    omega
  · obtain ⟨g, hg⟩ := corrected_census_realized_sub off z.val.2 enough
    have fits : Nonempty (BlankOrder rev (keptWord R w) g) := by
      apply (has_attachment _ _).mpr
      intro a
      rw [all_slots_blank,← orbitDemand_actual_list rev B.hr g,hg]
      exact (Nat.le_add_right _ _).trans (room a)
    let d := Classical.choice fits
    refine ⟨⟨sewBlank B.hr d,?_⟩⟩
    funext a
    have p := (Pairing.blank rev (keptWord R w)).sew_stock d B.hr a
    change demand rev (asks rev g) a + (sewBlank B.hr d).stock a = _ at p
    rw [all_slots_blank,← orbitDemand_actual_list rev B.hr g,hg] at p
    change (sewBlank B.hr d).stock a = demand rev (attachedWord R r w) a +
      (slotCount (keptWord R w) a - (orbitDemand rev c a + demand rev (attachedWord R r w) a))
    have r₁ := room a
    change orbitDemand rev c a + (sewBlank B.hr d).stock a = _ at p
    omega

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_stage_stock_and_pool

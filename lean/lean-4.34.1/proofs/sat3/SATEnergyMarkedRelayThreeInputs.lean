module

public import SATEnergyActualEndpointCavity
public import SATEnergyActualRoundMass
@[expose] public section

/-!
# Every marked relay is covered by the exact three physical events

Starting in the full soft-unset event, an opposite clause emits only
if the same removed-star record is still soft/unset, its transmitting
child is genuinely soft/unset and asks false now, and its other child
is either old hard-false or already soft-false at the start of the
round. The two child events belong to their single actual reports.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def appendedChildAt (p : WholeStar) (e : WholeClauseHalf) (b : Bool) :
    PhysicalChildIndex (gatherStar (appendOpposite p e)) :=
  ⟨true,⟨p.1.1,(by change p.1.1 < p.1.1+1; omega)⟩,b⟩

def actualChildInput (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (c : PhysicalChildIndex p) : MarkAndLabels := (r c,labelBelow Z (physicalChildAddress p c))

def actualBootFalseEvent (i : Fin 3) (t : ℕ) : Set MarkAndLabels :=
  (fun x : MarkAndLabels => rootWarning x.1) ⁻¹' {true} ∪ actualOldFalseEvent i t

theorem actualBootFalseEvent_measurable (i : Fin 3) (t : ℕ) : MeasurableSet (actualBootFalseEvent i t) :=
  ((rootWarning_measurable.comp measurable_fst) (measurableSet_singleton _)).union
    (actualOldFalseEvent_measurable i t)

theorem branchSidePort_exhaust (k : Fin 3) (h : k ≠ 0) : ∃ b,k=branchSidePort b := by
  fin_cases k
  · exact (h rfl).elim
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem branchSidePort_distinct (b : Bool) : branchSidePort (!b) ≠ branchSidePort b := by
  cases b <;> decide

theorem branchSidePort_nonzero (b : Bool) : branchSidePort b ≠ 0 := by
  cases b <;> decide

theorem actualStarEndpoint_tie (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (c : PhysicalChildIndex p)
    (t : ℕ) :
    trueTie (starClockWorld i p r Z) (branchParent i (physicalChildAddress p c))
      (branchSidePort c.2.2) t =
      trueTie (inputClockWorld i (actualChildInput p r Z c)) none i t := by
  unfold trueTie
  rw [show branchSidePort c.2.2 = branchSidePort (physicalChildAddress p c).2.2 from rfl,namedBranchEndpoint]
  simp [namedRootPort,inputClockWorld,actualChildInput,starClockWorld,isolateClockHalf,buildIsolatedHalf,labelBelow]

theorem actualStarEndpoint_fallback (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (c : PhysicalChildIndex p) :
    trueFallback (starClockWorld i p r Z) (branchParent i (physicalChildAddress p c))
      (branchSidePort c.2.2) =
      trueFallback (inputClockWorld i (actualChildInput p r Z c)) none i := by
  unfold trueFallback
  rw [show branchSidePort c.2.2 = branchSidePort (physicalChildAddress p c).2.2 from rfl,namedBranchEndpoint]
  simp [namedRootPort,inputClockWorld,actualChildInput,starClockWorld,isolateClockHalf,buildIsolatedHalf,labelBelow]

theorem actualStarEndpoint_queryInput (i : Fin 3) (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (c : PhysicalChildIndex p) (hb : ∀ d,(r c d).1 = indexedPhysicalHalf p c)
    (hs : trueSoft (starClockWorld i p r Z) none i) (L : ℕ) :
    let w := starClockWorld i p r Z
    let x := inputClockWorld i (actualChildInput p r Z c)
    trueCavityReq w (actualClockHistory w L) (branchParent i (physicalChildAddress p c)) (branchSidePort c.2.2) =
      trueCavityReq x (actualClockHistory x L) none i := by
  have hh := actualStarEndpointQuery i p r Z c hb hs L
  dsimp only [inputClockWorld,actualChildInput,buildIsolatedHalf]
  rw [show bareFromHistory (r c) = indexedPhysicalHalf p c from hb 0]
  exact hh

theorem actualMarkedRelay_three_input_cover (p : WholeStar) (e : WholeClauseHalf)
    (r : ChildHistoryFamily (gatherStar (appendOpposite p e))) (Z : HalfClockLabels)
    (i : Fin 3) (L : ℕ)
    (hb : ∀ b d,(r (appendedChildAt p e b) d).1 =
      indexedPhysicalHalf (gatherStar (appendOpposite p e)) (appendedChildAt p e b)) :
    let w := starClockWorld i _ r Z
    let c : PhysicalRootClause := some ((i,[]),true,p.1.1)
    (trueSoft w none i ∧ isolatedClock i L (gatherStar (appendOpposite p e),assembledHalf _ r,Z) = L ∧
      actualClockHistory w (L+1) (c,0) L) →
    let q := gatherStar p
    let rr := restrictKeptReports p e r
    (assembledHalf q rr,Z) ∈ actualVacancyEvent i L ∧
      ∃ b,actualChildInput _ r Z (appendedChildAt p e b) ∈ actualAskEvent i L false ∧
        actualChildInput _ r Z (appendedChildAt p e (!b)) ∈ actualBootFalseEvent i L := by
  let P := gatherStar (appendOpposite p e)
  let w := starClockWorld i P r Z
  let c : PhysicalRootClause := some ((i,[]),true,p.1.1)
  let x := fun b => actualChildInput P r Z (appendedChildAt p e b)
  let q := gatherStar p
  let rr := restrictKeptReports p e r
  change (trueSoft w none i ∧ isolatedClock i L (P,assembledHalf P r,Z) = L ∧ _)
    → (assembledHalf q rr,Z) ∈ actualVacancyEvent i L ∧
      ∃ b,x b ∈ actualAskEvent i L false ∧ x (!b) ∈ actualBootFalseEvent i L
  intro h
  obtain ⟨⟨hs0,hu0⟩,k,hReady,hReq⟩ := actualMarkedRelay_unset_cover p e r Z i L h
  have hs : trueSoft w none i := h.1
  have he (b : Bool) : namedRootPort c (branchSidePort b) = ((i,[(true,p.1.1,b)]),true) :=
    namedBranchEndpoint i (true,p.1.1,b)
  have hard (b : Bool) : sceneHardMark w.1 (namedRootPort c (branchSidePort b)).1 =
      isolatedHardRead i (x b).1 := by
    rw [he]
    exact actualStarEndpointHard i P r Z (appendedChildAt p e b) (hb b) hs
  have query (b : Bool) (d : ℕ) : trueCavityReq w (actualClockHistory w d) c (branchSidePort b) =
      trueCavityReq (inputClockWorld i (x b)) (actualClockHistory (inputClockWorld i (x b)) d) none i :=
    actualStarEndpoint_queryInput i P r Z (appendedChildAt p e b) (hb b) hs d
  have tie (b : Bool) : trueTie w c (branchSidePort b) = trueTie (inputClockWorld i (x b)) none i := by
    funext t
    exact actualStarEndpoint_tie i P r Z (appendedChildAt p e b) t
  have fallback (b : Bool) : trueFallback w c (branchSidePort b) = trueFallback (inputClockWorld i (x b)) none i :=
    actualStarEndpoint_fallback i P r Z (appendedChildAt p e b)
  refine ⟨⟨?_,hu0⟩,?_⟩
  · change isolatedHardRead i (assembledHalf q rr) = none
    rw [← isolatedHard_matches i (assembledHalf q rr,Z)]
    exact hs0
  obtain ⟨_,hNo,_,hne,hSk,hclk,hold⟩ := hReady
  obtain ⟨b,rfl⟩ := branchSidePort_exhaust k hne
  refine ⟨b,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [← hard]; exact hSk
  · change firstClock L (trueCavityReq (inputClockWorld i (x b))
      (actualClockHistory (inputClockWorld i (x b)) L) none i) = L
    rw [← query b L]
    exact hclk
  · change trueCavityReq (inputClockWorld i (x b)) (actualClockHistory (inputClockWorld i (x b)) (L+1))
      none i L false
    rwa [← query b (L+1)]
  by_cases hOther : trueSoft w c (branchSidePort (!b))
  · have hread := hold (branchSidePort (!b)) (branchSidePort_distinct b) (branchSidePort_nonzero (!b)) hOther
    rw [query (!b) L,tie (!b),fallback (!b)] at hread
    exact Or.inr ⟨(hard (!b)).symm ▸ hOther,hread.1,hread.2⟩
  · have hn : sceneHardMark w.1 (namedRootPort c (branchSidePort (!b))).1 ≠ some true := by
      have hn := hNo (branchSidePort (!b))
      change sceneHardMark w.1 (namedRootPort c (branchSidePort (!b))).1 ≠
          some (namedRootPort c (branchSidePort (!b))).2 at hn
      rw [he] at hn ⊢
      exact hn
    have hf : isolatedHardRead i (x (!b)).1 = some false := by
      rw [← hard]
      cases hh : sceneHardMark w.1 (namedRootPort c (branchSidePort (!b))).1 with
      | none => exact (hOther hh).elim
      | some b => cases b; rfl; exact (hn hh).elim
    exact Or.inl ((isolatedHard_false i (buildIsolatedHalf (x (!b)))).mp
      ((isolatedHard_matches i (x (!b))).trans hf))

#print axioms actualMarkedRelay_three_input_cover
end Response.SATModel.EnergyBridge

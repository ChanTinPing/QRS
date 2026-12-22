module

public import CriticalQueryActualLateStopReadoutCommute
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

def stoppedVisibleKnown (W T r : ℕ) : ExactLateStopTape W T r→ℕ
  | none=>0
  | some z=>(ordinalFromCounts (finalHistory z.1.val [] z.2.1)).known

def putFirstOrdinalPairs {k r : ℕ} (h : k≤r) (G : Finset (Fin k×Fin k)) :
    Finset (Fin r×Fin r) :=
  G.image (Prod.map (Fin.castLE h) (Fin.castLE h))

def putRemainingOrdinalPairs {k r : ℕ} (h : k≤r) (G : Finset (Fin (r-k)×Fin (r-k))) :
    Finset (Fin r×Fin r) :=
  let f := fun i : Fin (r-k)=>Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd k i)
  G.image (Prod.map f f)

def stoppedPrefixOrdinalPairs (W T r : ℕ) : ExactLateStopTape W T r→Finset (Fin r×Fin r)
  | none=>∅
  | some z=>
    let k := (ordinalFromCounts (finalHistory z.1.val [] z.2.1)).known
    if h : k≤r then
      putFirstOrdinalPairs h (finiteOrdinalPairs k (ordinalObservedEdges W r z.1.val [] z.2))
    else ∅

def assembleStoppedOrdinalPairs (W T r : ℕ)
    (z : ExactLateStopTape W T r×Finset (Fin r×Fin r)) : Finset (Fin r×Fin r) :=
  match z.1 with
  | none=>∅
  | some _=>stoppedPrefixOrdinalPairs W T r z.1∪z.2

theorem ordinal_splice_fin_transport {k r : ℕ} (h : k≤r)
    (E : Finset (Fin k×Fin k)) (F : Finset (Fin (r-k)×Fin (r-k))) :
    let e : Fin k ⊕ Fin (r-k) ≃ Fin r :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
    (concatenateDisjointPairs E F).image (Prod.map e e)=
      putFirstOrdinalPairs h E∪putRemainingOrdinalPairs h F := by
  dsimp only
  simp only [concatenateDisjointPairs,image_union,image_image,putFirstOrdinalPairs,putRemainingOrdinalPairs]
  rfl

theorem actual_stop_discovered_length_is_visible
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r K n : ℕ) (hr : r≤(univ : Finset V).card) (hn : n≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hw : 0<(orderedTrueTape G W n (initCanonical univ r hr)).mass w)
    (j : Fin (n+1)) (hStop : firstLateEmpty K n (mapPath Prod.fst n w)=some j.val) :
    let g := actualLateMaskMarkSet G W r 0 0 d
    let a := exactLateStopReadout W K n r (chronologicalMarkedReadout g n [] w)
    let z := takeTape n j.val (Nat.le_of_lt_succ j.isLt) w
    stoppedVisibleKnown W n r a=(chronologicalOrderedBirths (finalHistory j.val [] z)).length := by
  let T := initCanonical (univ : Finset V) r hr
  let h := Nat.le_of_lt_succ j.isLt
  let z := takeTape n j.val h w
  have hTrueFull := ordered_true_tape_is_path_law G T W n []
  have ht : 0<(pathLaw (orderedTrueKernel G T W) [] n).mass w := by
    rw [←hTrueFull]
    exact hw
  have hz : 0<(pathLaw (orderedTrueKernel G T W) [] j.val).mass z := by
    classical
    have he := generic_take_tape_law (orderedTrueKernel G T W) [] n j.val h
    rw [←he]
    unfold mapLaw pushMass
    refine ht.trans_le ?_
    have hh (y : Path (IntegerAction W×OrderedArrival W V) n) (_ : y∈univ) :
        0≤(if takeTape n j.val h y=z then (pathLaw (orderedTrueKernel G T W) [] n).mass y else 0) := by
      split
      · exact (pathLaw (orderedTrueKernel G T W) [] n).nonneg _
      · rfl
    simpa only [z,ite_eq_left rfl] using! single_le_sum hh (mem_univ w)
  have hInit := true_ordered_ordinal_initial G W r hr d
  have hSmall : ([] : List (IntegerAction W×OrderedArrival W V)).length+j.val≤r := by
    simpa only [List.length_nil,zero_add] using h.trans hn
  have hL := (true_ordered_ordinal_path G T W r j.val d [] hInit hSmall hCap z hz).2.1.aligned.1
  dsimp only
  rw [true_visible_stopped_prefix_literal G W r K n d w j hStop,stoppedVisibleKnown,
    chronological_marked_readout_count_projection]
  change (ordinalFromCounts (finalHistory j.val [] (mapPath Prod.fst j.val z))).known=
    (chronologicalOrderedBirths (finalHistory j.val [] z)).length
  have hMap : (finalHistory j.val [] z).map Prod.fst=finalHistory j.val [] (mapPath Prod.fst j.val z):=
    actual_late_history_project Prod.fst j.val [] z
  rw [←hMap]
  exact hL

theorem reference_stop_discovered_length_is_visible
    {V : Type*} [DecidableEq V] (R : Finset V) (W K n : ℕ) (d : V)
    (hW : R.card≤W+2) (hn : n≤R.card) (x : Finset V→Bool)
    (j : Fin (n+1)) (hStop : firstLateEmpty K n (refMacroCountPath R W n x)=some j.val) :
    stoppedVisibleKnown W n R.card (exactLateStopReadout W K n R.card
      (refMacroCountPath R W n x,refMacroExactMarkPath R W n d x))=(refMacroDiscovered R x j.val).length := by
  rw [reference_visible_stopped_prefix_literal R W K n d x j hStop,stoppedVisibleKnown,
    refMacroCountPath,report_prefix_history_at_zero]
  have hj := (Nat.le_of_lt_succ j.isLt).trans hn
  have hI := ref_macro_discovered_aligned R x j.val hj
  have hA := (ordinary_reference_count_state_aligned R x W j.val hW hj).2
  rw [←hA,←hI.2.1,List.toFinset_card_of_nodup hI.1]

/-- Observe a graph on just the closed components completed at the
first late empty. Keep an explicit missing-stop atom. -/
def stoppedClosedGraphReadout (W K T r : ℕ) (z : CriticalExactPrefixTape W T r) :
    Option (Fin (T+1) × Fin (r+1) × Finset (Fin r×Fin r)) := by
  classical
  let a := exactLateStopReadout W K T r z
  exact match a with
  | none=>none
  | some obs=>
    let k := stoppedVisibleKnown W T r a
    if h : k≤r then some (obs.1,⟨k,Nat.lt_succ_of_le h⟩,stoppedPrefixOrdinalPairs W T r a)
    else none

theorem exact_tape_tv_contracts_to_closed_graph {W K T r : ℕ}
    (A B : CriticalExactPrefixTape W T r→ℝ) (ε : ℝ) (h : EventTVBound A B ε) :
    let f := stoppedClosedGraphReadout W K T r
    EventTVBound (pushMass f A) (pushMass f B) ε := by
  exact eventTVBound_pushMass h _

#print axioms ordinal_splice_fin_transport
#print axioms actual_stop_discovered_length_is_visible
#print axioms reference_stop_discovered_length_is_visible
end
end JSP960.CriticalQuery.FixedSample

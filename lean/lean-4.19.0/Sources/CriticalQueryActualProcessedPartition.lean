module

public import CriticalQueryActualOrdinalSuffix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem actual_ordinal_active_drop (A : AbstractOrdinalFIFO) (p : ℕ)
    (hQ : ordinalQueueSuffix A p) (L : List V) (d : V) (hL : A.known=L.length) :
    A.queue.map (fun i=>L.getD i d)=L.drop p := by
  have ht : (L.take p).length=p := by
    rw [List.length_take,Nat.min_eq_left (hL ▸ hQ.1)]
  have hd : (L.drop p).length=A.known-p := by rw [List.length_drop,hL]
  have H := indexed_appended_births (L.take p) (L.drop p) d
  rwa [List.take_append_drop,ht,hd,←hQ.2] at H

def physicalProcessedOrdinals
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) : Prop :=
  let L := chronologicalOrderedBirths h
  let p := ordinalPopCount (h.map Prod.fst)
  L.Nodup ∧ (orderedFineCursor G T W h).state.processed=(L.take p).toFinset

omit [Fintype V] in
theorem physical_processed_roster_is_full_known_minus_active
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hP : physicalProcessedOrdinals G T W h)
    (hAl : physicalCountOrdinalAligned G T W d h)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst))) :
    (chronologicalOrderedBirths h).toFinset=knownRetained (orderedFineCursor G T W h).state := by
  let p := ordinalPopCount (h.map Prod.fst)
  let L := chronologicalOrderedBirths h
  let A := ordinalFromCounts (h.map Prod.fst)
  let C := orderedFineCursor G T W h
  have hAct : active C.state.queue=L.drop p :=
    hAl.2.symm.trans (actual_ordinal_active_drop A p hQ L d hAl.1)
  change L.toFinset=C.state.processed∪(active C.state.queue).toFinset
  rw [hP.2,hAct,←List.toFinset_append,List.take_append_drop]

omit [Fintype V] in
theorem physical_old_labels_at_parent
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (ys : List V)
    (hAl : physicalCountOrdinalAligned G T W d h)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)))
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::ys) :
    let p := ordinalPopCount (h.map Prod.fst)
    let L := chronologicalOrderedBirths h
    p<L.length ∧ L.getD p d=x := by
  let p := ordinalPopCount (h.map Prod.fst)
  let L := chronologicalOrderedBirths h
  let A := ordinalFromCounts (h.map Prod.fst)
  have hAl' : A.queue.map (fun j=>L.getD j d)=
      x::(ys++(orderedFineCursor G T W h).state.queue.next) := by
    rw [hAl.2,active,hNow,List.cons_append]
  have hN : A.queue≠[] := fun h=>by simp [h] at hAl'
  have hH := actual_ordinal_queue_head hQ hN
  have hp : p<L.length := by
    by_contra hh
    have hEn : A.known-p=0 := by have H := hAl.1; change A.known=L.length at H; omega
    have hQ' : ordinalQueueSuffix A p := hQ
    exact hN (hQ'.2.trans (by rw [hEn]; rfl))
  have h := congrArg List.head? hAl'
  rw [List.head?_map,hH] at h
  exact ⟨hp,Option.some.inj h⟩

#print axioms physical_processed_roster_is_full_known_minus_active
#print axioms physical_old_labels_at_parent
end
end JSP960.CriticalQuery.FixedSample

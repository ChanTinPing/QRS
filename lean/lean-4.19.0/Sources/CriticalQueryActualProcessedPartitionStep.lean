module

public import CriticalQueryActualProcessedPartition
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem chronological_births_nodup_append_unseen
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (r cap : ℕ)
    (hL : PairReplayLedger G T W d r cap h)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)))
    (hP : physicalProcessedOrdinals G T W h) (z : List V) (hZ : z.Nodup)
    (hz : z.toFinset⊆(orderedFineCursor G T W h).state.unseen) :
    (chronologicalOrderedBirths h++z).Nodup := by
  rw [List.nodup_append]
  refine ⟨hP.1,hZ,?_⟩
  intro a ha b hb he
  subst b
  have hU := hz (List.mem_toFinset.mpr hb)
  have hD := List.mem_toFinset.mpr ha
  rw [physical_processed_roster_is_full_known_minus_active G T W d h hP hL.aligned hQ,
    knownRetained] at hD
  rcases mem_union.mp hD with hh|hh
  · exact disjoint_left.mp hL.live.2.2.2.2.1 hh hU
  · exact disjoint_left.mp hL.live.2.2.1 hh hU

theorem physical_processed_ordinals_after_restart
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (r cap : ℕ)
    (hL : PairReplayLedger G T W d r cap h)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)))
    (hP : physicalProcessedOrdinals G T W h) (x : V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=[])
    (hX : x∈(orderedFineCursor G T W h).state.unseen)
    (hQu : 0<(orderedFineCursor G T W h).quota) :
    physicalProcessedOrdinals G T W ((none,some (.inr x))::h) := by
  let C := orderedFineCursor G T W h
  let L := chronologicalOrderedBirths h
  let p := ordinalPopCount (h.map Prod.fst)
  change x∈C.state.unseen at hX
  change 0<C.quota at hQu
  change C.state.queue.current=[] at hNow
  have hp : p≤L.length := hL.aligned.1 ▸ hQ.1
  have hF : C.quota-1≤(C.state.unseen.erase x).card := by
    have h := card_erase_add_one hX
    have hV := C.valid
    change C.quota≤C.state.unseen.card at hV
    omega
  have hB : x∈C.state.unseen ∧ 0<C.quota ∧ C.quota-1≤(C.state.unseen.erase x).card :=
    ⟨hX,hQu,hF⟩
  have hNext : orderedFineCursor G T W ((none,some (.inr x))::h)=
      ⟨actualRestart C.state x,C.quota-1,hF⟩ := by
    change orderedCanonicalAdvance G W C (some (.inr x))=_
    simp only [orderedCanonicalAdvance,hNow,eraseOrderArrival,canonicalAdvance,dite_eq_left hB]
  refine ⟨chronological_births_nodup_append_unseen G T W d h r cap hL hQ hP [x]
    (by simp) (by simpa using hX),?_⟩
  rw [hNext]
  change C.state.processed=((L++[x]).take p).toFinset
  rw [List.take_append_of_le_length hp]
  exact hP.2

theorem physical_processed_ordinals_after_pop
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (r cap : ℕ)
    (hL : PairReplayLedger G T W d r cap h)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)))
    (hP : physicalProcessedOrdinals G T W h) (x : V) (xs : List V)
    (k : Fin (W+3)) (w : Path (Option V) k.val)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hDraw : orderedDrawAdmissible (hostHits G x (orderedFineCursor G T W h).state.unseen) k.val w)
    (hFeas : let C:=orderedFineCursor G T W h
      let H:=drawnOrderFinset k.val w
      H⊆hostHits G x C.state.unseen ∧ H.card≤C.quota ∧
        C.quota-H.card≤(C.state.unseen\hostHits G x C.state.unseen).card) :
    physicalProcessedOrdinals G T W ((some k,orderedChildPayload k w)::h) := by
  let C := orderedFineCursor G T W h
  let L := chronologicalOrderedBirths h
  let p := ordinalPopCount (h.map Prod.fst)
  let zs := drawnOrderList k.val w
  obtain ⟨hp,hX⟩ := physical_old_labels_at_parent G T W d h x xs hL.aligned hQ hNow
  have hp' : p+1≤L.length := hp
  obtain ⟨hZ,hLen,hSub⟩ := ordered_draw_admissible_geometry _ _ _ hDraw
  have hBU : zs.toFinset⊆C.state.unseen := by
    rw [←drawnOrderFinset_eq_list]
    exact hSub.trans (filter_subset _ _)
  have hNext := ordered_canonical_update_pop G W C x xs k w hNow hFeas
  refine ⟨chronological_births_nodup_append_unseen G T W d h r cap hL hQ hP zs hZ hBU,?_⟩
  change (orderedCanonicalAdvance G W C (orderedChildPayload k w)).state.processed=
    ((L++zs).take (p+1)).toFinset
  rw [hNext,List.take_append_of_le_length hp',List.take_succ_eq_append_getElem hp,List.toFinset_append]
  change insert x C.state.processed=(L.take p).toFinset∪{L[p]}
  have hh : L[p]=x := by
    have hGet : L.getD p d=L[p] := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp,Option.getD_some]
    exact hGet.symm.trans hX
  rw [hP.2,hh]
  change insert x (L.take p).toFinset=(L.take p).toFinset∪{x}
  ext y
  simp only [mem_insert,mem_union,mem_singleton,or_comm]

#print axioms physical_processed_ordinals_after_pop
#print axioms physical_processed_ordinals_after_restart
end
end JSP960.CriticalQuery.FixedSample

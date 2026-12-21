module

public import CriticalQueryOrdinalReadSchedule
public import CriticalQueryPhysicalOrderedAtom
@[expose] public section

/-! The source of each ordinal label is the literal ordered discovery
list, not an independently sampled replacement. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
def orderedArrivalBirthList {W : ℕ} : OrderedArrival W V→List V
  | none => []
  | some (.inr x) => [x]
  | some (.inl s) => drawnOrderList s.1.val s.2

omit [DecidableEq V] in
def chronologicalOrderedBirths {W : ℕ} : List (IntegerAction W×OrderedArrival W V)→List V
  | [] => []
  | z::h => chronologicalOrderedBirths h++orderedArrivalBirthList z.2

theorem actual_ordered_pop_preserves_ordinal_labels
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (T : CanonicalCursor V)
    (x : V) (rest : List V) (m : Fin (W+3)) (w : Path (Option V) m.val)
    (hOld : T.state.queue.current=x::rest)
    (hFeas : let H := drawnOrderFinset m.val w
      H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
        T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card)
    (hDraw : orderedDrawAdmissible (hostHits G x T.state.unseen) m.val w)
    (h : List (IntegerAction W×OrderedArrival W V)) (d : V)
    (hAligned : let A := ordinalFromCounts (h.map Prod.fst)
      let labels := chronologicalOrderedBirths h
      A.known=labels.length ∧
        A.queue.map (fun i=>labels.getD i d)=active T.state.queue) :
    let h' := (some m,orderedChildPayload m w)::h
    let A' := ordinalFromCounts (h'.map Prod.fst)
    let labels' := chronologicalOrderedBirths h'
    let T' := orderedCanonicalAdvance G W T (orderedChildPayload m w)
    A'.known=labels'.length ∧ A'.queue.map (fun i=>labels'.getD i d)=active T'.state.queue := by
  dsimp only at *
  let A := ordinalFromCounts (h.map Prod.fst)
  let labels := chronologicalOrderedBirths h
  let born := drawnOrderList m.val w
  obtain ⟨hSize,hA⟩:=hAligned
  change A.known=labels.length at hSize
  change A.queue.map (fun i=>labels.getD i d)=active T.state.queue at hA
  have hI := ordinal_from_counts_invariant (h.map Prod.fst)
  obtain ⟨_,hLen,_⟩:=ordered_draw_admissible_geometry _ _ _ hDraw
  change born.length=m.val at hLen
  rw [ordered_canonical_update_pop G W T x rest m w hOld hFeas]
  change A.known+m.val=(labels++born).length ∧
    (A.queue.tail++List.range' A.known m.val).map (fun i=>(labels++born).getD i d)=
      active (actualPop G T.state x born).queue
  constructor
  · rw [List.length_append,hSize,hLen]
  · rw [List.map_append,hSize,←hLen,
      old_ordinal_labels_do_not_move A.queue.tail labels born d
        (fun i hi=>by rw [←hSize]; exact hI.1 i (List.mem_of_mem_tail hi)),
      indexed_appended_births,List.map_tail,hA]
    have hneq : T.state.queue.current≠[] := by simp [hOld]
    exact (fifo_exact_pop _ _ hneq).symm

theorem actual_ordered_new_child_parent_is_host_edge
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (T : CanonicalCursor V)
    (x : V) (rest : List V) (m : Fin (W+3)) (w : Path (Option V) m.val)
    (hOld : T.state.queue.current=x::rest)
    (hDraw : orderedDrawAdmissible (hostHits G x T.state.unseen) m.val w)
    (h : List (IntegerAction W×OrderedArrival W V)) (d : V)
    (hAligned : let A := ordinalFromCounts (h.map Prod.fst)
      let labels := chronologicalOrderedBirths h
      A.known=labels.length ∧
        A.queue.map (fun i=>labels.getD i d)=active T.state.queue)
    (i : ℕ) (hi : i∈ordinalBirthIndices (ordinalFromCounts (h.map Prod.fst)) (some m)) :
    let h' := (some m,orderedChildPayload m w)::h
    let A' := ordinalFromCounts (h'.map Prod.fst)
    let labels' := chronologicalOrderedBirths h'
    ∃ b,A'.parent i=some b ∧ G.Adj (labels'.getD b d) (labels'.getD i d) := by
  dsimp only at *
  let A := ordinalFromCounts (h.map Prod.fst)
  let labels := chronologicalOrderedBirths h
  let born := drawnOrderList m.val w
  obtain ⟨hSize,hA⟩:=hAligned
  change A.known=labels.length at hSize
  change A.queue.map (fun i=>labels.getD i d)=active T.state.queue at hA
  obtain ⟨hN,hLen,hS⟩:=ordered_draw_admissible_geometry _ _ _ hDraw
  have hHead : ∃ xs,A.queue.map (fun i=>labels.getD i d)=x::xs := by
    rw [hA]
    exact ⟨rest++T.state.queue.next,by simp [active,hOld]⟩
  obtain ⟨b,hB,hX,hIdx⟩:=true_ordered_pop_parent_of_all_new_positions W A labels born d x m hSize hLen.symm
    (ordinal_from_counts_invariant (h.map Prod.fst)) hHead i hi
  change ∃ b,(ordinalStep A (some m)).parent i=some b ∧
    G.Adj ((labels++born).getD b d) ((labels++born).getD i d)
  refine ⟨b,hB,?_⟩
  rw [hX]
  have hLabel : (labels++born).getD i d∈born := by
    have hI : (labels++born).getD i d∈(List.range' labels.length born.length).map
        (fun j=>(labels++born).getD j d) := List.mem_map.mpr ⟨i,hIdx,rfl⟩
    simpa only [indexed_appended_births] using hI
  have hLabel' : (labels++born).getD i d∈hostHits G x T.state.unseen := by
    apply hS
    rw [drawnOrderFinset_eq_list]
    exact List.mem_toFinset.mpr hLabel
  exact (mem_filter.mp hLabel').2

#print axioms actual_ordered_pop_preserves_ordinal_labels
#print axioms actual_ordered_new_child_parent_is_host_edge
end
end JSP960.CriticalQuery.FixedSample


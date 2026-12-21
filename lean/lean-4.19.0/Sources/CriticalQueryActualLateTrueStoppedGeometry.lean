module

public import CriticalQueryActualLateOrderedOrdinalEdges
public import CriticalQueryActualLateOrderedStoppedResidual
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem take_whole_tape {A : Type*} (n : ℕ) (w : Path A n) :
    takeTape n n (le_refl n) w=w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    change (w.1,takeTape n n (le_refl n) w.2)=w
    rw [ih]
    rfl

theorem first_late_empty_endpoint_geometry {W : ℕ} (K j : ℕ)
    (a : Path (IntegerAction W) j) (ha : firstLateEmpty K j a=some j) :
    let h := finalHistory j [] a
    K≤ordinalPopCount h ∧ (ordinalFromCounts h).queue=[] := by
  have h := (mem_filter.mp ((first_late_empty_exact K j a).2 j ha).1).2
  change K≤ordinalPopCount (finalHistory j [] (chronologicalFixedCounts (finiteCountCalendar j a) j)) ∧
     (ordinalFromCounts (finalHistory j [] (chronologicalFixedCounts (finiteCountCalendar j a) j))).queue=[] at h
  rw [count_calendar_prefix j j (le_refl j) a,take_whole_tape] at h
  exact h

set_option maxHeartbeats 950000 in
theorem true_visible_stop_exact_geometry
    (G : SimpleGraph V) [DecidableRel G.Adj] (W r K j : ℕ)
    (hr : r≤(univ : Finset V).card) (hj : j≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hw : 0<(orderedTrueTape G W j (initCanonical univ r hr)).mass w)
    (hStop : firstLateEmpty K j (mapPath Prod.fst j w)=some j) :
    let F := orderedForwardCursor G W j (initCanonical univ r hr) w
    let L := chronologicalOrderedBirths (finalHistory j [] w)
    active F.state.queue=[] ∧ L.Nodup ∧ L.toFinset=F.state.processed ∧
      K≤L.length ∧ L.length+F.quota=r := by
  let T := initCanonical (univ : Finset V) r hr
  let h := finalHistory j [] w
  let A := ordinalFromCounts (h.map Prod.fst)
  let p := ordinalPopCount (h.map Prod.fst)
  let L := chronologicalOrderedBirths h
  let F := orderedFineCursor G T W h
  have hW : 0<(pathLaw (orderedTrueKernel G T W) [] j).mass w := by
    have hLaw := ordered_true_tape_is_path_law G T W j []
    change orderedTrueTape G W j T=_ at hLaw
    rw [←hLaw]
    exact hw
  have hInit := true_ordered_ordinal_initial G W r hr d
  have hE : ([] : List (IntegerAction W×OrderedArrival W V)).length+j≤r := by simpa using hj
  have hQ := (true_ordered_ordinal_path G T W r j d [] hInit hE hCap w hW).2
  have hMap : h.map Prod.fst=finalHistory j [] (mapPath Prod.fst j w) := by
    exact actual_late_history_project Prod.fst j [] w
  have hLate : K≤p ∧ A.queue=[] := by
    have hG := first_late_empty_endpoint_geometry K j (mapPath Prod.fst j w) hStop
    unfold p A
    rw [hMap]
    exact hG
  have hEmpty : active F.state.queue=[] :=
    hQ.1.aligned.2.symm.trans (by rw [hLate.2,List.map_nil])
  have hP : L.toFinset=knownRetained F.state :=
    physical_processed_roster_is_full_known_minus_active G T W d h hQ.2.2.2 hQ.1.aligned hQ.2.2.1
  have hFine : orderedForwardCursor G W j T w=F := ordered_forward_equals_fine_cursor G T W j [] w
  have hK0 : p≤A.known := hQ.2.2.1.1
  have hLen : A.known=L.length:=hQ.1.aligned.1
  have hQuota : F.quota+A.known=r:=hQ.2.1
  rw [hFine]
  change active F.state.queue=[] ∧ L.Nodup ∧ L.toFinset=F.state.processed ∧
    K≤L.length ∧ L.length+F.quota=r
  refine ⟨hEmpty,hQ.2.2.2.1,?_,hLate.1.trans (hLen ▸ hK0),by omega⟩
  simpa only [knownRetained,oldActive,hEmpty,List.toFinset_nil,union_empty] using hP

#print axioms true_visible_stop_exact_geometry
end
end JSP960.CriticalQuery.FixedSample

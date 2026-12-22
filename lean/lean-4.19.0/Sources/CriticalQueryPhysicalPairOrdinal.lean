module

public import CriticalQueryPhysicalPairFixedCounts
public import CriticalQueryLiteralOrderedBirths
@[expose] public section

/-! The selected rank of a physical ordered row and the fixed global birth
ordinal read the same literal host label. The target parents and the
availability of the two paths are checked before reading the row. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ordinal_draw_label_read
    (U : Finset V) (m : ℕ) (w : Path (Option V) m)
    (h : orderedDrawAdmissible U m w) (i : Fin m) (d : V) :
    (drawnOrderList m w).getD i.val d=((pathEquiv (Option V) m w i).getD d) := by
  induction m generalizing U with
  | zero => exact i.elim0
  | succ m ih =>
    obtain ⟨a,tail⟩:=w
    cases a with
    | none => exact False.elim h
    | some x =>
      have ht : orderedDrawAdmissible (U.erase x) m tail := h.2
      refine Fin.cases ?_ (fun i=>?_) i
      · rfl
      · change (x::drawnOrderList m tail).getD (i.val+1) d =
          ((pathEquiv (Option V) m tail i).getD d)
        exact ih _ _ ht i

omit [Fintype V] in
theorem physical_rank_equals_new_global_ordinal
    (U : Finset V) (m : ℕ) (w : Path (Option V) m)
    (h : orderedDrawAdmissible U m w) (i : Fin m) (d : V) (old : List V) :
    (old++drawnOrderList m w).getD (old.length+i.val) d =
      ((pathEquiv (Option V) m w i).getD d) := by
  rw [←ordinal_draw_label_read U m w h i d]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    ←List.getD_eq_getElem?_getD]

theorem ordered_pair_target_chronological_birth
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (T : CanonicalCursor V)
    (x : V) (xs : List V) (m : Fin (W+3)) (w : Path (Option V) m.val)
    (hOld : T.state.queue.current=x::xs)
    (hDraw : orderedDrawAdmissible (hostHits G x T.state.unseen) m.val w)
    (hFit : m.val≤(hostHits G x T.state.unseen).card)
    (h : List (IntegerAction W×OrderedArrival W V)) (d : V)
    (C : PairArms V) (side : Bool) (D loss : ℝ)
    (hPend : 0<PairArms.pending C side)
    (hRoom : D≤((neighbors G x).card:ℝ))
    (hLoss : ((neighbors G x).card:ℝ)-((hostHits G x T.state.unseen).card:ℝ)≤loss)
    (i : ℕ)
    (hAl : let A:=ordinalFromCounts (h.map Prod.fst)
           let L:=chronologicalOrderedBirths h
           A.known=L.length ∧ A.queue.map (fun j=>L.getD j d)=active T.state.queue)
    (hIdx : i∈ordinalBirthIndices (ordinalFromCounts (h.map Prod.fst)) (some m))
    (hFocus : ∃ parent,
      (ordinalFromCounts (h.map Prod.fst)).queue.head?=some parent ∧
      PairArms.focus C side=(chronologicalOrderedBirths h).getD parent d) :
    let B := ordinalFromCounts (h.map Prod.fst)
    let h' := (some m,orderedChildPayload m w)::h
    let slot := pairPhysicalSlot G (canonicalArrival T) (some m) C (some (side,i-B.known)) D loss
    slot=some (side,i-B.known) ∧
      pairRankArrival C slot d (orderedChildPayload m w)=
        C.reveal (some side) ((chronologicalOrderedBirths h').getD i d) := by
  dsimp only at *
  let B := ordinalFromCounts (h.map Prod.fst)
  let L := chronologicalOrderedBirths h
  obtain ⟨hBL,hActive⟩:=hAl
  obtain ⟨p,hp,hFp⟩:=hFocus
  change B.queue.head?=some p at hp
  change B.queue.map (fun j=>L.getD j d)=active T.state.queue at hActive
  change B.known=L.length at hBL
  have hs : PairArms.focus C side=x := by
    obtain ⟨ys,hys⟩:=List.head?_eq_some_iff.mp hp
    rw [hys,List.map_cons,active,hOld,List.cons_append,List.cons.injEq] at hActive
    exact hFp.trans hActive.1
  have hb : B.known ≤ i ∧ i < B.known+m.val :=
    (ordinal_birth_indices_interval B (some m) i).mp hIdx
  have hi : i-B.known<m.val := by omega
  have hr : canonicalArrival T=.pop x T.state.unseen T.quota T.valid := by
    unfold canonicalArrival
    rw [hOld]
  have hsl : pairPhysicalSlot G (canonicalArrival T) (some m) C (some (side,i-B.known)) D loss=
      some (side,i-B.known) := by
    rw [hr]
    simp only [pairPhysicalSlot,ite_eq_left (⟨hFit,hi,hPend,hs,hRoom,hLoss⟩ :
      m.val≤(hostHits G x T.state.unseen).card ∧ i-B.known<m.val ∧ 0<PairArms.pending C side ∧
      PairArms.focus C side=x ∧ D≤((neighbors G x).card:ℝ) ∧
      ((neighbors G x).card:ℝ)-((hostHits G x T.state.unseen).card:ℝ)≤loss)]
  refine ⟨hsl,?_⟩
  rw [hsl]
  simp only [pairRankArrival,orderedChildPayload,dite_eq_left hi,chronologicalOrderedBirths,
    orderedArrivalBirthList]
  congr 1
  have hSum : L.length+(i-B.known)=i := by omega
  let z : Fin m.val := ⟨i-B.known,hi⟩
  change ((pathEquiv (Option V) m.val w z).getD d)=(L++drawnOrderList m.val w).getD i d
  rw [←physical_rank_equals_new_global_ordinal _ _ _ hDraw z d L]
  rw [show L.length+z.val=i from hSum]

#print axioms ordered_pair_target_chronological_birth
end
end JSP960.CriticalQuery.FixedSample

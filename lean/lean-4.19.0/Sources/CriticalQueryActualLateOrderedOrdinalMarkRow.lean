module

public import CriticalQueryActualLateOrderedOrdinalPath
public import CriticalQueryActualLateMarkDecodeGeometry
public import CriticalQueryActualLateOrderedRecordedPath
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem true_ordinal_full_mark_row_physical (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W r : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hI : trueOrderedOrdinalInvariant G T W r d h)
    (x : V)
    (m : Fin (W+3)) (w : Path (Option V) m.val)
    (hDraw : orderedDrawAdmissible (hostHits G x (orderedFineCursor G T W h).state.unseen) m.val w) :
    let S := orderedFineCursor G T W h
    let L := chronologicalOrderedBirths h
    let B := drawnOrderList m.val w
    let old := (active S.state.queue).tail.toFinset
    (actualLateMaskMarkSet G W r 0 0 d h (some m) (orderedChildPayload m w)).image
      (fun e=>(B.getD e.1.val d,L.getD e.2.val d))=
      (B.toFinset.product old).filter (fun z=>G.Adj z.1 z.2) := by
  classical
  let S := orderedFineCursor G T W h
  let A := ordinalFromCounts (h.map Prod.fst)
  let L := chronologicalOrderedBirths h
  let B := drawnOrderList m.val w
  let old := (active S.state.queue).tail.toFinset
  let val := fun e : Fin (W+3)×Fin r=>(B.getD e.1.val d,L.getD e.2.val d)
  have hCap : A.known≤r := by
    have hh := hI.2.1
    change S.quota+A.known=r at hh
    omega
  have hOld : A.queue.tail.map (fun j=>L.getD j d)=(active S.state.queue).tail := by
    have he := congrArg List.tail hI.1.aligned.2
    have ht (q : List ℕ) : (q.map (fun j=>L.getD j d)).tail = q.tail.map (fun j=>L.getD j d) := by
      cases q <;> rfl
    change (A.queue.map (fun j=>L.getD j d)).tail=(active S.state.queue).tail at he
    simpa only [ht] using he
  have hB : B.length=m.val := (ordered_draw_admissible_geometry _ _ _ hDraw).2.1
  change ((actualLateMaskMarkSet G W r 0 0 d h (some m) (orderedChildPayload m w)).image val)=_
  ext ab
  constructor
  · intro he
    obtain ⟨j,hj,rfl⟩:=mem_image.mp he
    obtain ⟨hM,hHit⟩:=(actual_literal_row_marker_iff G W r 0 0 d h m w j).mp hj
    have hQ : j∈Iio m ×ˢ lateOrdinalOldSlots r 0 (h.map Prod.fst) := by
      simpa only [lateOrdinalSurplusMask,Nat.zero_le,ite_true] using! hM
    obtain ⟨hc,hp⟩:=mem_product.mp hQ
    have hi0 : j.1<m := mem_Iio.mp hc
    have hi : j.1.val<B.length := by rw [hB]; exact hi0
    have ho := (full_mask_old_slot_iff_queue_tail r (h.map Prod.fst) j.2 hI.2.2.1).mp hp
    obtain ⟨hj,pos,hpos,hY⟩:=hHit
    have hNew : B.getD j.1.val d=pos := by
      rw [ordinal_draw_label_read _ _ _ hDraw ⟨j.1.val,hj⟩ d,hY]
      rfl
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
    · change B.getD j.1.val d∈B.toFinset
      rw [List.mem_toFinset,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    · change L.getD j.2.val d∈old
      unfold old
      rw [List.mem_toFinset,←hOld]
      exact List.mem_map.mpr ⟨j.2.val,ho,rfl⟩
    · change G.Adj (B.getD j.1.val d) (L.getD j.2.val d)
      rw [hNew]
      exact (mem_filter.mp hpos).2.symm
  · intro hA
    obtain ⟨hUV,hAdj⟩:=mem_filter.mp hA
    obtain ⟨hb,ho⟩:=mem_product.mp hUV
    obtain ⟨i,hi,hBornEq⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hb)
    change ab.2∈old at ho
    unfold old at ho
    rw [List.mem_toFinset,←hOld] at ho
    obtain ⟨j,hj,hJ⟩:=List.mem_map.mp ho
    have hJ_lt : j<A.known := (ordinal_from_counts_invariant (h.map Prod.fst)).1 _ (List.mem_of_mem_tail hj)
    have hi' : i<m.val := hB ▸ hi
    let e : Fin (W+3)×Fin r := (⟨i,hi'.trans m.isLt⟩,⟨j,hJ_lt.trans_le hCap⟩)
    refine mem_image.mpr ⟨e,?_,Prod.ext ?_ hJ⟩
    · apply (actual_literal_row_marker_iff G W r 0 0 d h m w e).mpr
      have hOldSlot : e.2∈lateOrdinalOldSlots r 0 (h.map Prod.fst) :=
        (full_mask_old_slot_iff_queue_tail r (h.map Prod.fst) e.2 hI.2.2.1).mpr hj
      refine ⟨?_,⟨hi',ab.1,?_,?_⟩⟩
      · simpa only [lateOrdinalSurplusMask,Nat.zero_le,ite_true] using! (mem_product.mpr ⟨mem_Iio.mpr (show e.1<m from hi'),hOldSlot⟩ : e∈Iio m ×ˢ lateOrdinalOldSlots r 0 (h.map Prod.fst))
      · change ab.1∈neighbors G (L.getD j d)
        rw [hJ]
        simp [neighbors,hostHits,hAdj.symm]
      · obtain ⟨b,hb⟩:=ordered_draw_rank_is_present _ _ _ hDraw ⟨i,hi'⟩
        have h : B.getD i d=b := by
          rw [ordinal_draw_label_read _ _ _ hDraw ⟨i,hi'⟩ d,hb]
          rfl
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,hBornEq] at h
        exact hb.trans (congrArg some h.symm)
    · change B.getD i d=ab.1
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,hBornEq]

#print axioms true_ordinal_full_mark_row_physical
end
end JSP960.CriticalQuery.FixedSample

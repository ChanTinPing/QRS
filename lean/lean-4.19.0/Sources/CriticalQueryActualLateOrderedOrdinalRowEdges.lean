module

public import CriticalQueryActualLateOrderedOrdinalMarkRow
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def symmetrizeOrderedPairs {X : Type*} [DecidableEq X] (A : Finset (X×X)) : Finset (X×X) :=
  A∪A.image Prod.swap

def ordinalObservedRow {W r : ℕ} (h : List (IntegerAction W)) (a : IntegerAction W)
    (marks : Finset (Fin (W+3)×Fin r)) : Finset (ℕ×ℕ) :=
  match a with
  | none=>∅
  | some m=>
    let K := (ordinalFromCounts h).known
    let p := ordinalPopCount h
    symmetrizeOrderedPairs ((range m.val).image (fun i=>(K+i,p))∪
      marks.image (fun e=>(K+e.1.val,e.2.val)))

omit [Fintype V] [DecidableEq V] in
theorem ordinal_append_getD {X : Type*} (L B : List X) (d : X) (i : ℕ) :
    (L++B).getD (L.length+i) d=B.getD i d := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,←List.getD_eq_getElem?_getD]

omit [Fintype V] [DecidableEq V] in
theorem ordinal_preappend_getD {X : Type*} (L B : List X) (d : X) (i : ℕ) (hi : i<L.length) :
    (L++B).getD i d=L.getD i d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem image_pair_labels_symmetrize {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X→Y) (E : Finset (X×X)) :
    (symmetrizeOrderedPairs E).image (Prod.map f f)=symmetrizeOrderedPairs (E.image (Prod.map f f)) := by
  simp only [symmetrizeOrderedPairs,image_union,image_image]
  rfl

omit [Fintype V] in
theorem decoded_forward_exact_marks (G : SimpleGraph V) [DecidableRel G.Adj] (C : LiveState V)
    (x : V) (B : Finset V) :
    decodedForwardBirthPairs x B (exactRecordedMarks G C B)=
      B.image (fun z => (z,x))∪(B.product (active C.queue).tail.toFinset).filter (fun z=>G.Adj z.1 z.2) := by
  ext ab
  rcases ab with ⟨z,y⟩
  simp only [decoded_forward_membership,mem_union,mem_filter,mem_insert,Prod.fst,Prod.snd]
  constructor
  · rintro ⟨hz,hy|hy⟩
    · exact Or.inl (mem_image.mpr ⟨z,hz,Prod.ext rfl hy.symm⟩)
    · rw [exactRecordedMarks,if_pos hz,hostHits,mem_filter] at hy
      exact Or.inr ⟨mem_product.mpr ⟨hz,hy.1⟩,hy.2⟩
  · rintro (hy|h)
    · obtain ⟨u,hu,hEq⟩:=mem_image.mp hy
      cases hEq
      exact ⟨hu,Or.inl rfl⟩
    · obtain ⟨hz,hy⟩:=mem_product.mp h.1
      refine ⟨hz,Or.inr ?_⟩
      rw [exactRecordedMarks,if_pos hz,hostHits,mem_filter]
      exact ⟨hy,h.2⟩

set_option maxHeartbeats 950000 in
theorem true_exact_ordinal_row_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W r : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hI : trueOrderedOrdinalInvariant G T W r d h)
    {a : IntegerAction W} {z : OrderedArrival W V} {E : LiveState V}
    (hs : LiteralLatePhysicalStep G W (orderedFineCursor G T W h).state a z E) :
    let labels := chronologicalOrderedBirths ((a,z)::h)
    let M := actualLateMaskMarkSet G W r 0 0 d h a z
    (ordinalObservedRow (h.map Prod.fst) a M).image (Prod.map (fun i=>labels.getD i d) (fun i=>labels.getD i d))=
      match orderedExactPhysicalEvent G (orderedFineCursor G T W h) W z with
      | none=>∅
      | some t=>t.edges := by
  classical
  cases hs with
  | restart x hc hu => simp [ordinalObservedRow,orderedExactPhysicalEvent,ExactBirthEvent.edges]
  | pop x xs m w hc hd =>
    let C := orderedFineCursor G T W h
    let A := ordinalFromCounts (h.map Prod.fst)
    let p := ordinalPopCount (h.map Prod.fst)
    let L := chronologicalOrderedBirths h
    let B := drawnOrderList m.val w
    let M := actualLateMaskMarkSet G W r 0 0 d h (some m) (orderedChildPayload m w)
    let f := fun i=>(L++B).getD i d
    have hLen : B.length=m.val := (ordered_draw_admissible_geometry _ _ _ hd).2.1
    have hSize : A.known=L.length := hI.1.aligned.1
    have hQ : A.queue.map (fun i=>L.getD i d)=active C.state.queue:=hI.1.aligned.2
    change C.state.queue.current=x::xs at hc
    have hNon : A.queue≠[] := by
      intro he
      rw [he,List.map_nil] at hQ
      simp [active,hc] at hQ
    have hP : f p=x := by
      have hHead := actual_ordinal_queue_head hI.2.2.1 hNon
      have he := congrArg List.head? hQ
      rw [List.head?_map,hHead,active,hc,List.cons_append,List.head?_cons] at he
      have hp : p<A.known := by
        obtain ⟨ls,hls⟩:=List.head?_eq_some_iff.mp hHead
        exact (ordinal_from_counts_invariant (h.map Prod.fst)).1 _ (by rw [hls]; simp [p])
      change (L++B).getD p d=x
      rw [ordinal_preappend_getD L B d p (hSize ▸ hp)]
      exact Option.some.inj he
    have fNew (i : ℕ) : f (A.known+i)=B.getD i d := by
      have he : (L++B).getD (A.known+i) d=(L++B).getD (L.length+i) d:=congrArg (fun k=>(L++B).getD (k+i) d) hSize
      exact he.trans (ordinal_append_getD L B d i)
    have hMap : Prod.map f f ∘ (fun i=>(A.known+i,p)) = fun i=>(B.getD i d,x) := by
      funext i
      change (f (A.known+i),f p)=(B.getD i d,x)
      rw [fNew,hP]
    have hTree :
        ((range m.val).image (fun i=>(A.known+i,p))).image (Prod.map f f)=B.toFinset.image (fun z=>(z,x)) := by
      rw [image_image,hMap]
      ext ab
      constructor
      · intro he
        obtain ⟨i,hi,rfl⟩:=mem_image.mp he
        refine mem_image.mpr ⟨B.getD i d,?_,rfl⟩
        have hi' : i<B.length := hLen ▸ mem_range.mp hi
        rw [List.mem_toFinset,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some]
        exact List.getElem_mem hi'
      · intro he
        obtain ⟨z,hz,rfl⟩:=mem_image.mp he
        obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
        refine mem_image.mpr ⟨i,mem_range.mpr (hLen ▸ hi),Prod.ext ?_ rfl⟩
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,he]
    have hMarks :
        (M.image (fun e=>(A.known+e.1.val,e.2.val))).image (Prod.map f f)=
          (B.toFinset.product (active C.state.queue).tail.toFinset).filter (fun a=>G.Adj a.1 a.2) := by
      rw [image_image,←true_ordinal_full_mark_row_physical G T W r d h hI x m w hd]
      apply image_congr
      intro e he
      have hM := (actual_literal_row_marker_iff G W r 0 0 d h m w e).mp he
      have hp := literal_surplus_mask_positional r 0 0 (h.map Prod.fst) m e hM.1
      simp only [Function.comp_apply,Prod.map_apply,fNew]
      congr 1
      change (L++B).getD e.2.val d=L.getD e.2.val d
      exact ordinal_preappend_getD L B d _ (hSize ▸ hp.2.2.1)
    change (symmetrizeOrderedPairs ((range m.val).image (fun i=>(A.known+i,p))∪
      M.image (fun e=>(A.known+e.1.val,e.2.val)))).image (Prod.map f f)=_
    rw [image_pair_labels_symmetrize,image_union,hTree,hMarks,←decoded_forward_exact_marks G C.state x B.toFinset]
    simp only [orderedExactPhysicalEvent,orderedChildPayload,hc,List.head?_cons,Option.map_some,
      ExactBirthEvent.edges,drawnOrderFinset_eq_list,decodedBirthPairs,symmetrizeOrderedPairs,B,C]
    rfl

#print axioms true_exact_ordinal_row_edges
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryActualLateReferencePhysicalEdgediff
public import CriticalQueryActualLateOrderedOrdinalEdges
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
def refMacroActualMarks (R : Finset V) (W : ℕ) (d : V) (x : Finset V→Bool) (i : ℕ) :
    Finset (Fin (W+3)×Fin R.card) :=
  (refMacroSlotSet R W x i).filter (fun u=>x (refMacroSlotPair R W d x i u)=true)

omit [Fintype V] [DecidableEq V] in
theorem getD_mem_iff_exists_slot {X : Type*} (B : List X) (d z : X) :
    z∈B ↔ ∃ i<B.length,B.getD i d=z := by
  constructor
  · intro hz
    obtain ⟨i,hi,h⟩:=List.mem_iff_getElem.mp hz
    exact ⟨i,hi,by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,h]⟩
  · rintro ⟨i,hi,he⟩
    rw [←he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi

omit [Fintype V] in
theorem ref_macro_mark_pair_image (R : Finset V) (W : ℕ) (hW : R.card≤W+2) (d : V)
    (x : Finset V→Bool) (i : ℕ) (hi : i<R.card) (m : Fin (W+3))
    (hm : physicalReferenceCountStep R W i x=some m) :
    let G := referenceRosterGraph R x
    let s := referenceActionState R (fun _=>True) x i
    let L := refMacroDiscovered R x i
    let B := refMacroBirth R x i
    (refMacroActualMarks R W d x i).image (fun e=>(B.getD e.1.val d,L.getD e.2.val d))=
      (B.toFinset.product s.queue.tail.toFinset).filter (fun z=>G.Adj z.1 z.2) := by
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  let L := refMacroDiscovered R x i
  let B := refMacroBirth R x i
  let H := referenceGraphHistory (physicalReferenceCountStep R W) i x
  let p := s.processed.card
  let G := referenceRosterGraph R x
  have hAl := ref_macro_discovered_aligned R x i hi.le
  change L.Nodup ∧ L.toFinset=s.found ∧ s.queue=L.drop p at hAl
  have hLK : L.length=(ordinalFromCounts H).known := by
    have hh := (ordinary_reference_count_state_aligned R x W i hW hi.le).2
    change s.found.card=(ordinalFromCounts H).known at hh
    rw [←hh,←hAl.2.1,List.toFinset_card_of_nodup hAl.1]
  have hLen : B.length=m.val := (ref_macro_row_nonroot_size R W hW x i hi m hm).1
  have hPop : ordinalPopCount H=p := ref_macro_pop_count R W x i hi.le
  have hLr : L.length≤R.card := by
    rw [←List.toFinset_card_of_nodup hAl.1,hAl.2.1]
    exact card_le_card (referenceActionState_clean R (fun _=>True) x i).found
  change (refMacroActualMarks R W d x i).image _=_
  ext ab
  rcases ab with ⟨z,u⟩
  constructor
  · intro h
    obtain ⟨e,he,hEq⟩:=mem_image.mp h
    have hS := (mem_filter.mp he).1
    have hBit := (mem_filter.mp he).2
    have hG := ref_macro_slot_geometry R W hW x d i hi e hS
    change e.1.val<B.length ∧ e.2.val<L.length ∧ B.getD e.1.val d∉s.found ∧
      L.getD e.2.val d∈s.queue.tail ∧ B.getD e.1.val d∈t.found ∧ L.getD e.2.val d∈s.found at hG
    have hZ := congrArg Prod.fst hEq
    have hU := congrArg Prod.snd hEq
    change B.getD e.1.val d=z at hZ
    change L.getD e.2.val d=u at hU
    change x {B.getD e.1.val d,L.getD e.2.val d}=true at hBit
    rw [hZ,hU] at hG hBit
    refine mem_filter.mpr ⟨mem_product.mpr ⟨List.mem_toFinset.mpr ((getD_mem_iff_exists_slot B d z).mpr
      ⟨e.1.val,hG.1,hZ⟩),List.mem_toFinset.mpr hG.2.2.2.1⟩,?_⟩
    exact ⟨(referenceActionState_clean R (fun _=>True) x (i+1)).found hG.2.2.2.2.1,
      (referenceActionState_clean R (fun _=>True) x i).found hG.2.2.2.2.2,
      (fun hh=>by change z=u at hh; exact hG.2.2.1 (hh.symm ▸ hG.2.2.2.2.2)),hBit⟩
  · intro h
    obtain ⟨hP,hE⟩:=mem_filter.mp h
    obtain ⟨hz,hu⟩:=mem_product.mp hP
    obtain ⟨b,hb,hZ⟩:=(getD_mem_iff_exists_slot B d z).mp (List.mem_toFinset.mp hz)
    have hTail : s.queue.tail=L.drop (p+1) := by
      rw [hAl.2.2,←List.drop_drop]
      cases L.drop p <;> rfl
    have hU : u∈L.drop (p+1) := by rw [←hTail]; exact List.mem_toFinset.mp hu
    obtain ⟨j,hj,hU'⟩:=List.mem_iff_getElem.mp hU
    have hL : p+1+j<L.length := by rw [List.length_drop] at hj; omega
    have hu' : L.getD (p+1+j) d=u := by
      rw [List.getElem_drop] at hU'
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hL,Option.getD_some,hU']
    have hb' : b<m.val := hLen ▸ hb
    let e : Fin (W+3)×Fin R.card := (⟨b,hb'.trans m.isLt⟩,⟨p+1+j,hL.trans_le hLr⟩)
    have hSlot : e∈refMacroSlotSet R W x i := by
      change e∈lateOrdinalSurplusMask R.card 0 0 H (physicalReferenceCountStep R W i x)
      rw [hm]
      simp only [lateOrdinalSurplusMask,Nat.zero_le,if_true]
      apply mem_product.mpr
      refine ⟨mem_Iio.mpr hb',mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      change ordinalPopCount H<p+1+j ∧ p+1+j<(ordinalFromCounts H).known ∧
          p+1+j∉ordinalClosedBall (ordinalFromCounts H) 0 (ordinalPopCount H)
      rw [hPop,←hLK]
      exact ⟨by omega,hL,by simp only [ordinalClosedBall,mem_singleton]; omega⟩
    have hBit : x (refMacroSlotPair R W d x i e)=true := by
      change x {B.getD b d,L.getD (p+1+j) d}=true
      rw [hZ,hu']
      exact hE.2.2.2
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨hSlot,hBit⟩,Prod.ext hZ hu'⟩

set_option maxHeartbeats 1100000 in
omit [Fintype V] in
theorem ref_macro_visible_row_edges (R : Finset V) (W : ℕ) (hW : R.card≤W+2) (d : V)
    (x : Finset V→Bool) (hTF : erTriangleFree R x) (i : ℕ) (hi : i<R.card) :
    let G := referenceRosterGraph R x
    let s := referenceActionState R (fun _=>True) x i
    let t := referenceActionState R (fun _=>True) x (i+1)
    let H := referenceGraphHistory (physicalReferenceCountStep R W) i x
    let f := fun k=>(refMacroDiscovered R x (i+1)).getD k d
    literalInducedPairs G t.found=literalInducedPairs G s.found∪
      (ordinalObservedRow H (physicalReferenceCountStep R W i x) (refMacroActualMarks R W d x i)).image (Prod.map f f) := by
  let G := referenceRosterGraph R x
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  let C := refMacroLiveState R x i
  let L := refMacroDiscovered R x i
  let B := refMacroBirth R x i
  let H := referenceGraphHistory (physicalReferenceCountStep R W) i x
  let A := ordinalFromCounts H
  let p := ordinalPopCount H
  let f := fun k=>(L++B).getD k d
  have hL := ref_macro_discovered_aligned R x i hi.le
  change L.Nodup ∧ L.toFinset=s.found ∧ s.queue=L.drop s.processed.card at hL
  have hKnown : A.known=L.length := by
    have he := (ordinary_reference_count_state_aligned R x W i hW hi.le).2
    change s.found.card=A.known at he
    rw [←he,←hL.2.1,List.toFinset_card_of_nodup hL.1]
  have hPop : p=s.processed.card := ref_macro_pop_count R W x i hi.le
  have hStep : t.found=s.found∪B.toFinset := (ref_macro_row_decomposition R x i hi).2.1
  have hC := ref_macro_live_state_invariant R x i
  have hK : knownRetained C=s.found := ref_macro_live_state_known R x i
  change literalInducedPairs G t.found=literalInducedPairs G s.found∪
    (ordinalObservedRow H (physicalReferenceCountStep R W i x) (refMacroActualMarks R W d x i)).image (Prod.map f f)
  cases hQ : s.queue with
  | nil =>
    obtain ⟨z,hZ,hB⟩:=ref_macro_root_only R x i hi hQ
    have hA : active C.queue=[] := by change _++[]= _; simp [refMacroLiveState,C,s,hQ]
    have hx : z∈R∩C.unseen := mem_inter.mpr ⟨(mem_sdiff.mp hZ).1,hZ⟩
    have hPos := true_fifo_restart_no_new_edges G R C hC z hx hA
    rw [knownRetained_restart C z hA,hK] at hPos
    have hm : physicalReferenceCountStep R W i x=none := by
      change physicalReferenceIntegerCount R W s x=none
      simp [physicalReferenceIntegerCount,hQ]
    change B=[z] at hB
    rw [hm,ordinalObservedRow,image_empty,union_empty,hStep,hB]
    have hE : s.found∪([z] : List V).toFinset=insert z s.found := by ext u; simp [or_comm]
    rw [hE]
    exact hPos
  | cons v Q =>
    let m : Fin (W+3) := ⟨min (W+2) ((R\s.found).filter (fun u=>x {v,u}=true)).card,
      (min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩
    have hm : physicalReferenceCountStep R W i x=some m := by
      change physicalReferenceIntegerCount R W s x=some m
      simp [physicalReferenceIntegerCount,hQ,m]
    have hB : B.length=m.val := (ref_macro_row_nonroot_size R W hW x i hi m hm).1
    have hOld : C.queue.current=v::Q := hQ
    have hBorn : B.toFinset=children G v C.unseen R := ref_macro_pop_children_exact R x i hi v Q hQ
    have hN := true_fifo_pop_exact_marks_decoder G R C hC (reference_roster_graph_no_triangle R x hTF) v Q B hOld hBorn
    dsimp only at hN
    rw [knownRetained_pop G C v Q B hOld,hK,←hStep,←exactRecordedMarks_keep_decoder] at hN
    have hParent : f p=v := by
      have hDrop := congrArg List.head? hL.2.2
      rw [hQ,List.head?_cons,List.head?_drop,←hPop] at hDrop
      have hLen : p<L.length := by
        by_contra hn
        have h0 := List.getElem?_eq_none (Nat.le_of_not_gt hn)
        rw [h0] at hDrop
        contradiction
      rw [show f p=(L++B).getD p d from rfl,ordinal_preappend_getD L B d p hLen,List.getD_eq_getElem?_getD,←hDrop]
      rfl
    have hNew (k : ℕ) : f (A.known+k)=B.getD k d := by
      change (L++B).getD (A.known+k) d=_
      rw [hKnown,ordinal_append_getD]
    have hMap : Prod.map f f ∘ (fun k=>(A.known+k,p)) = fun k=>(B.getD k d,v) := by
      funext k
      change (f (A.known+k),f p)=(B.getD k d,v)
      rw [hNew,hParent]
    have hTree :
        ((range m.val).image (fun k=>(A.known+k,p))).image (Prod.map f f)=B.toFinset.image (fun z=>(z,v)) := by
      rw [image_image,hMap]
      ext ab
      constructor
      · intro he
        obtain ⟨k,hK,rfl⟩:=mem_image.mp he
        exact mem_image.mpr ⟨B.getD k d,List.mem_toFinset.mpr ((getD_mem_iff_exists_slot _ _ _).mpr
          ⟨k,hB ▸ mem_range.mp hK,rfl⟩),rfl⟩
      · intro he
        obtain ⟨z,hz,rfl⟩:=mem_image.mp he
        obtain ⟨k,hK,he⟩:=(getD_mem_iff_exists_slot B d z).mp (List.mem_toFinset.mp hz)
        exact mem_image.mpr ⟨k,mem_range.mpr (hB ▸ hK),Prod.ext he rfl⟩
    let M := refMacroActualMarks R W d x i
    have hMarks : (M.image (fun e=>(A.known+e.1.val,e.2.val))).image (Prod.map f f)=
        (B.toFinset.product s.queue.tail.toFinset).filter (fun z=>G.Adj z.1 z.2) := by
      rw [image_image,←ref_macro_mark_pair_image R W hW d x i hi m hm]
      apply image_congr
      intro e he
      have hSlot : e∈refMacroSlotSet R W x i := (mem_filter.mp he).1
      have hLt : e.2.val<L.length := (ref_macro_slot_geometry R W hW x d i hi e hSlot).2.1
      change (f (A.known+e.1.val),f e.2.val)=(B.getD e.1.val d,L.getD e.2.val d)
      exact Prod.ext (hNew _) (ordinal_preappend_getD L B d _ hLt)
    rw [hm]
    change literalInducedPairs G t.found=literalInducedPairs G s.found∪
      (symmetrizeOrderedPairs ((range m.val).image (fun k=>(A.known+k,p))∪
        M.image (fun e=>(A.known+e.1.val,e.2.val)))).image (Prod.map f f)
    have hTail : (active C.queue).tail=s.queue.tail := by simp [active,C,refMacroLiveState,s]
    rw [image_pair_labels_symmetrize,image_union,hTree,hMarks,←hTail,←decoded_forward_exact_marks G C v B.toFinset]
    exact hN

#print axioms ref_macro_mark_pair_image
#print axioms ref_macro_visible_row_edges
end
end JSP960.CriticalQuery.FixedSample

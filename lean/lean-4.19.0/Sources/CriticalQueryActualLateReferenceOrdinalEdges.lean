module

public import CriticalQueryActualLateReferenceOrdinalRowEdges
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ref_macro_mark_path_is_report_path (R : Finset V) (W K : ℕ) (d : V) (x : Finset V→Bool) :
    refMacroExactMarkPath R W K d x=referenceGraphReportPath (fun i y=>refMacroActualMarks R W d y i) K 0 x := by
  apply frozen_path_eq_of_pointwise
  intro i
  rw [reference_graph_path_pointwise,frozen_path_at_eq_path_equiv]
  simp only [refMacroExactMarkPath,Equiv.apply_symm_apply,zero_add,refMacroActualMarks]

omit [Fintype V] in
theorem ref_macro_discovery_suffix (R : Finset V) (x : Finset V→Bool) (i j : ℕ) (h : i≤j) :
    ∃ B,refMacroDiscovered R x j=refMacroDiscovered R x i++B := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ j _ ih =>
    obtain ⟨B,hB⟩:=ih
    exact ⟨B++refMacroBirth R x j,by rw [refMacroDiscovered,hB,List.append_assoc]⟩

omit [Fintype V] in
theorem ref_macro_ordinal_row_pairs_bounded (R : Finset V) (W : ℕ) (hW : R.card≤W+2) (d : V)
    (x : Finset V→Bool) (i : ℕ) (hi : i<R.card) :
    let H := referenceGraphHistory (physicalReferenceCountStep R W) i x
    ∀ e∈ordinalObservedRow H (physicalReferenceCountStep R W i x) (refMacroActualMarks R W d x i),
      e.1<(refMacroDiscovered R x (i+1)).length ∧ e.2<(refMacroDiscovered R x (i+1)).length := by
  let H := referenceGraphHistory (physicalReferenceCountStep R W) i x
  let A := ordinalFromCounts H
  let p := ordinalPopCount H
  let s := referenceActionState R (fun _=>True) x i
  let L := refMacroDiscovered R x i
  let B := refMacroBirth R x i
  let M := refMacroActualMarks R W d x i
  have hKnown : A.known=L.length := by
    have hAl := ref_macro_discovered_aligned R x i hi.le
    have he := (ordinary_reference_count_state_aligned R x W i hW hi.le).2
    change s.found.card=A.known at he
    rw [←he,←hAl.2.1,List.toFinset_card_of_nodup hAl.1]
  change ∀ e∈ordinalObservedRow H (physicalReferenceCountStep R W i x) M,
    e.1<(L++B).length ∧ e.2<(L++B).length
  cases hA : physicalReferenceCountStep R W i x with
  | none => simp [ordinalObservedRow]
  | some m =>
    have ⟨hLen,hQ⟩:=ref_macro_row_nonroot_size R W hW x i hi m hA
    change B.length=m.val at hLen
    have hPop : p=s.processed.card := ref_macro_pop_count R W x i hi.le
    have hp : p<A.known := by
      have he : s.found.card=A.known := (ordinary_reference_count_state_aligned R x W i hW hi.le).2
      have hc : s.found.card=s.processed.card+s.queue.length :=
        (referenceActionState_clean R (fun _=>True) x i).card_known
      have hh : 0<s.queue.length := List.length_pos_iff.mpr hQ
      omega
    let E := (range m.val).image (fun k=>(A.known+k,p))∪M.image (fun e=>(A.known+e.1.val,e.2.val))
    have hE (a : ℕ×ℕ) (ha : a∈E) : a.1<A.known+m.val ∧ a.2<A.known+m.val := by
      rcases mem_union.mp ha with ha|ha
      · obtain ⟨k,hk,rfl⟩:=mem_image.mp ha
        have hk' := mem_range.mp hk
        exact ⟨by dsimp; omega,by dsimp; omega⟩
      · obtain ⟨j,hj,rfl⟩:=mem_image.mp ha
        have hG := ref_macro_slot_geometry R W hW x d i hi j (mem_filter.mp hj).1
        have h1 : j.1.val<m.val := hLen ▸ hG.1
        have h2 : j.2.val<A.known := hKnown ▸ hG.2.1
        exact ⟨by dsimp; omega,by dsimp; omega⟩
    intro e he
    change e∈symmetrizeOrderedPairs E at he
    rw [List.length_append,←hKnown,hLen]
    rcases mem_union.mp he with he|he
    · exact hE e he
    · obtain ⟨j,hj,rfl⟩:=mem_image.mp he
      exact And.symm (hE j hj)

set_option maxHeartbeats 1000000 in
omit [Fintype V] in
theorem ref_macro_visible_tape_edges (R : Finset V) (W : ℕ) (hW : R.card≤W+2) (d : V)
    (x : Finset V→Bool) (hTF : erTriangleFree R x) (k n : ℕ) (hK : k+n≤R.card) :
    let C := physicalReferenceCountStep R W
    let D := fun i y=>refMacroActualMarks R W d y i
    let G := referenceRosterGraph R x
    let s := referenceActionState R (fun _=>True) x k
    let t := referenceActionState R (fun _=>True) x (k+n)
    let L := refMacroDiscovered R x (k+n)
    let f := fun y=>L.getD y d
    let B := ordinalObservedEdges W R.card n (referenceGraphHistory C k x)
      (referenceGraphReportPath C n k x,referenceGraphReportPath D n k x)
    literalInducedPairs G t.found=literalInducedPairs G s.found∪B.image (Prod.map f f) := by
  induction n generalizing k with
  | zero => simp [ordinalObservedEdges]
  | succ n ih =>
    let G := referenceRosterGraph R x
    let C := physicalReferenceCountStep R W
    let D := fun i y=>refMacroActualMarks R W d y i
    let H := referenceGraphHistory C k x
    let F := fun i=>(referenceActionState R (fun _=>True) x i).found
    let L := refMacroDiscovered R x (k+1)
    let L' := refMacroDiscovered R x ((k+1)+n)
    let B := ordinalObservedRow H (C k x) (D k x)
    let E := ordinalObservedEdges W R.card n (referenceGraphHistory C (k+1) x)
      (referenceGraphReportPath C n (k+1) x,referenceGraphReportPath D n (k+1) x)
    let f := fun y=>L'.getD y d
    have hk : k<R.card := by omega
    have hR := ref_macro_visible_row_edges R W hW d x hTF k hk
    have hB := ref_macro_ordinal_row_pairs_bounded R W hW d x k hk
    have hExt : B.image (Prod.map f f)=B.image (Prod.map (fun z=>L.getD z d) (fun z=>L.getD z d)) := by
      obtain ⟨X,hX⟩:=ref_macro_discovery_suffix R x (k+1) ((k+1)+n) (Nat.le_add_right _ _)
      change L'=L++X at hX
      apply image_congr
      intro z hz
      have hh := hB z hz
      change Prod.map (fun y=>L'.getD y d) (fun y=>L'.getD y d) z =
        Prod.map (fun y=>L.getD y d) (fun y=>L.getD y d) z
      rw [hX]
      exact Prod.ext (ordinal_preappend_getD L X d z.1 hh.1) (ordinal_preappend_getD L X d z.2 hh.2)
    have hk' : (k+1)+n≤R.card := by omega
    have hI := ih (k+1) hk'
    change literalInducedPairs G (F ((k+1)+n))=literalInducedPairs G (F (k+1))∪E.image (Prod.map f f) at hI
    rw [show k+(n+1)=(k+1)+n by omega]
    change literalInducedPairs G (F ((k+1)+n))=literalInducedPairs G (F k)∪(B∪E).image (Prod.map f f)
    rw [hI,image_union,hExt,←union_assoc]
    rw [←hR]

omit [Fintype V] in
theorem reference_critical_visible_edges_decode (R : Finset V) (W K : ℕ)
    (hW : R.card≤W+2) (hK : K≤R.card) (d : V) (x : Finset V→Bool) (hTF : erTriangleFree R x) :
    let s := referenceActionState R (fun _=>True) x K
    let L := refMacroDiscovered R x K
    let B := ordinalObservedEdges W R.card K [] (refMacroCountPath R W K x,refMacroExactMarkPath R W K d x)
    literalInducedPairs (referenceRosterGraph R x) s.found=
      B.image (Prod.map (fun i=>L.getD i d) (fun i=>L.getD i d)) := by
  rw [ref_macro_mark_path_is_report_path]
  have h := ref_macro_visible_tape_edges R W hW d x hTF 0 K (by simpa only [zero_add] using hK)
  simpa only [refMacroCountPath,zero_add,referenceGraphHistory,referenceActionState,referenceActionTime,
    AnchoredExposure.run,refFIFOStart,literalInducedPairs,empty_product,filter_empty,empty_union] using h

#print axioms reference_critical_visible_edges_decode
end
end JSP960.CriticalQuery.FixedSample

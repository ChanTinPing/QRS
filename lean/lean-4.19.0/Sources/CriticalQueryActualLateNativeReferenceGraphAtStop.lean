module

public import CriticalQueryActualLateNativeReferenceClosedFibre
public import CriticalQueryActualLateNativePhysicalGraphAtStop
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem native_reference_stop_roster (R : Finset V) (j : ℕ) (hj : j≤R.card) (x : Finset V→Bool) :
    let F := referenceActionState R (fun _=>True) x j
    let L := refMacroDiscovered R x j
    let H := (R\F.found).toList
    (L++H).Nodup ∧ (L++H).toFinset=R ∧ L.length+H.length=R.card := by
  let F := referenceActionState R (fun _=>True) x j
  let L := refMacroDiscovered R x j
  let H := (R\F.found).toList
  obtain ⟨hN,hA,_⟩ := ref_macro_discovered_aligned R x j hj
  change L.toFinset=F.found at hA
  have hF : F.found⊆R := (referenceActionState_clean R (fun _=>True) x j).found
  have hH : H.toFinset=R\F.found := toList_toFinset _
  have he : (L++H).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hN,nodup_toList _,?_⟩
    intro z hL w hB hzw
    subst w
    have hZ : z∈F.found := hA ▸ List.mem_toFinset.mpr hL
    have hY : z∈R\F.found := hH ▸ List.mem_toFinset.mpr hB
    exact (mem_sdiff.mp hY).2 hZ
  have he' : (L++H).toFinset=R := by rw [List.toFinset_append,hA,hH,union_sdiff_of_subset hF]
  have hl := List.toFinset_card_of_nodup he
  rw [he',List.length_append] at hl
  exact ⟨he,he',hl.symm⟩

def nativeFinListEmbedding (L : List V) (d : V) (hN : L.Nodup) (k : ℕ) (hK : L.length=k) : Fin k↪V := by
  refine ⟨fun i=>L.getD i.val d,?_⟩
  subst k
  exact getD_fin_of_nodup_injective L d hN

theorem native_fin_list_embedding_image (L : List V) (d : V) (hN : L.Nodup) (k : ℕ) (hK : L.length=k) :
    (univ : Finset (Fin k)).map (nativeFinListEmbedding L d hN k hK)=L.toFinset := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i,_,rfl⟩:=mem_map.mp hx
    have hi : i.val<L.length := by rw [hK]; exact i.isLt
    unfold nativeFinListEmbedding
    simp only [Function.Embedding.coeFn_mk,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      Option.getD_some,List.mem_toFinset]
    exact List.getElem_mem _
  · intro hx
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    have hi' : i<k := hK ▸ hi
    apply mem_map.mpr
    refine ⟨⟨i,hi'⟩,mem_univ _,?_⟩
    change L.getD i d=x
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,he]

set_option maxHeartbeats 2300000 in
theorem native_reference_labelled_adjacency_at_stop
    (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2) (hj : j≤T) (hT : T≤R.card)
    (d : V) (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j) :
    let G := referenceRosterGraph R x
    let F := referenceActionState R (fun _=>True) x j
    let L := refMacroDiscovered R x j
    let U := R\F.found
    let H := U.toList
    let k := L.length
    let P := readEnumerationPairs (fun i : Fin k=>L.getD i.val d) (literalInducedPairs G F.found)
    ∃ hK : k≤R.card, ∃ _hH : H.length=R.card-k,
      nativeVisibleClosedGraph W K T R.card (refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)=
        some (⟨k,Nat.lt_succ_of_le hK⟩,putFirstOrdinalPairs hK P) ∧
      uniformlyRelabelPairs (nativeOrdinalSamplePairs G R.card d R)=
        uniformlyRelabelPairs (putFirstOrdinalPairs hK P∪
          putRemainingOrdinalPairs hK (nativeOrdinalSamplePairs G (R.card-k) d U)) := by
  dsimp only
  let G := referenceRosterGraph R x
  let F := referenceActionState R (fun _=>True) x j
  let L := refMacroDiscovered R x j
  let U := R\F.found
  let H := U.toList
  let P := readEnumerationPairs (fun i : Fin L.length=>L.getD i.val d) (literalInducedPairs G F.found)
  let Q := readEnumerationPairs (fun i : Fin H.length=>H.getD i.val d) (literalInducedPairs G U)
  have he := native_reference_stop_roster R j (hj.trans hT) x
  change (L++H).Nodup ∧ (L++H).toFinset=R ∧ L.length+H.length=R.card at he
  obtain ⟨hN,hS,hlen⟩ := he
  obtain ⟨hK,hRead⟩ := native_reference_closed_readout_at_stop R W K T j hW hj hT d x hTF hStop
  have hh : H.length=R.card-L.length := by omega
  refine ⟨hK,hh,hRead,?_⟩
  have hRaw := reference_critical_finite_spliced_readout R W K T j hW hj hT d x hTF hStop
  dsimp only at hRaw
  have hDecode := reference_critical_visible_edges_decode R W j hW (hj.trans hT) d x hTF
  obtain ⟨hNod,_,_⟩ := ref_macro_discovered_aligned R x j (hj.trans hT)
  let B := ordinalObservedEdges W R.card j [] (refMacroCountPath R W j x,refMacroExactMarkPath R W j d x)
  have hBound : ∀ e∈B,e.1<L.length ∧ e.2<L.length := by
    unfold B
    rw [ref_macro_mark_path_is_report_path]
    have h := reference_critical_visible_edges_bounded R W 0 j hW (by simpa only [zero_add] using hj.trans hT) d x
    simpa only [zero_add,refMacroCountPath,referenceGraphHistory] using h
  have hP := bounded_ordinal_edge_pullback L d hNod B hBound
  dsimp only at hDecode hP
  rw [←hDecode] at hP
  have heq : readEnumerationPairs (Sum.elim (fun i : Fin L.length=>L.getD i.val d)
      (fun i : Fin H.length=>H.getD i.val d)) (literalInducedPairs G R)=
      concatenateDisjointPairs P Q := by
    rw [show P=finiteOrdinalPairs L.length B from hP]
    unfold Q G H U F L B
    simpa only [toList_toFinset] using hRaw
  have hRelabel := native_spliced_labelled_sample_read G R L H d R.card hN hS hlen P Q heq
  dsimp only at hRelabel
  rw [native_concat_ordinal_cast hlen] at hRelabel
  have hLocal : Q.image (Prod.map (finCongr hh) (finCongr hh))=nativeOrdinalSamplePairs G (R.card-L.length) d U := by
    unfold Q
    rw [←read_enumeration_equiv_image]
    rfl
  rw [hLocal] at hRelabel
  exact hRelabel

#print axioms native_reference_labelled_adjacency_at_stop
end
end JSP960.CriticalQuery.FixedSample

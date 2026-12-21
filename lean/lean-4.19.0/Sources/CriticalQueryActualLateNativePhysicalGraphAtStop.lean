module

public import CriticalQueryActualLateNativeTailRelabel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_concat_ordinal_cast {k l r : ℕ} (h : k+l=r)
    (P : Finset (Fin k×Fin k)) (Q : Finset (Fin l×Fin l)) :
    let hk : k≤r := by omega
    let hl : l=r-k := by omega
    let e := finSumFinEquiv.trans (finCongr h)
    (concatenateDisjointPairs P Q).image (Prod.map e e)=
      putFirstOrdinalPairs hk P∪putRemainingOrdinalPairs hk (Q.image (Prod.map (finCongr hl) (finCongr hl))) := by
  have hk : k≤r := by omega
  have hl : l=r-k := by omega
  subst l
  dsimp only
  rw [ordinal_splice_fin_transport hk]
  have he : finCongr (rfl : r-k=r-k)=Equiv.refl (Fin (r-k)) := by ext x; rfl
  simp only [he,Equiv.refl_apply,show Prod.map (id : Fin (r-k)→Fin (r-k)) id=id from
    funext (fun z=>by cases z; rfl),image_id]
  have hI : Q.image (Prod.map (Equiv.refl (Fin (r-k))) (Equiv.refl (Fin (r-k))))=Q := by
    have he' : Prod.map (Equiv.refl (Fin (r-k))) (Equiv.refl (Fin (r-k)))=id := by funext z; cases z; rfl
    rw [he',image_id]
  rw [hI]

set_option maxHeartbeats 2900000 in
/-- On each genuine positive stop, the actual retained sample graph
is recovered by the literal ordinal prefix and the hole graph of the
same sample, after the common final uniform labeling. This statement
does not yet replace the latter by ER. -/
theorem native_true_labelled_adjacency_at_stop
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (W r K j : ℕ) (hr : r≤(univ : Finset V).card) (hj : j≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (S : Finset V) (hS : S∈(univ : Finset V).powersetCard r)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hw : 0<(orderedSampleTape G W S j (initCanonical univ r hr)).mass w)
    (hStop : firstLateEmpty K j (mapPath Prod.fst j w)=some j) :
    let T := initCanonical (univ : Finset V) r hr
    let F := orderedForwardCursor G W j T w
    let a := exactLateStopReadout W K j r
      (chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w)
    ∃ hk : stoppedVisibleKnown W j r a≤r,
    uniformlyRelabelPairs (nativeOrdinalSamplePairs G r d S)=
      uniformlyRelabelPairs (assembleStoppedOrdinalPairs W j r (a,
        putRemainingOrdinalPairs hk
          (nativeOrdinalSamplePairs G (r-stoppedVisibleKnown W j r a) d (S∩F.state.unseen)))) := by
  dsimp only
  let T := initCanonical (univ : Finset V) r hr
  let F := orderedForwardCursor G W j T w
  let L := chronologicalOrderedBirths (finalHistory j [] w)
  let H := (S∩F.state.unseen).toList
  let marked := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w
  let a := exactLateStopReadout W K j r marked
  let u := ordinalObservedEdges W r j [] marked
  let P := finiteOrdinalPairs L.length u
  let Q := readEnumerationPairs (fun i : Fin H.length=>H.getD i.val d)
    (literalInducedPairs G H.toFinset)
  have hW : 0<(orderedTrueTape G W j T).mass w :=
    actual_ordered_sample_positive_implies_true_positive G T W j hCap S hS w hw
  obtain ⟨_,hN,hSet,hLen⟩ := true_stopped_sample_roster_concatenation G W r K j hr hj d hCap S hS w hw hStop
  change (L++H).length=r at hLen
  rw [List.length_append] at hLen
  have hk : L.length≤r := by omega
  have hl : H.length=r-L.length := by omega
  have hRead := true_critical_finite_spliced_readout G hTF W r K j hr hj d hCap S hS w hw hStop
  have hRelabel := native_spliced_labelled_sample_read G S L H d r hN hSet hLen P Q hRead
  have hK := actual_stop_discovered_length_is_visible G W r K j hr hj d hCap w hW (Fin.last j) hStop
  simp only [Fin.val_last,take_whole_tape] at hK
  change stoppedVisibleKnown W j r a=L.length at hK
  have hAS := true_visible_stopped_prefix_literal G W r K j d w (Fin.last j) hStop
  simp only [Fin.val_last,take_whole_tape] at hAS
  change a=some ⟨Fin.last j,marked⟩ at hAS
  have hPre : stoppedPrefixOrdinalPairs W j r a=putFirstOrdinalPairs hk P := by
    have hKnow : (ordinalFromCounts (finalHistory j [] marked.1)).known=L.length := by
      rw [hAS,stoppedVisibleKnown] at hK
      exact hK
    rw [hAS]
    unfold stoppedPrefixOrdinalPairs
    dsimp only [Fin.val_last]
    have hk' : (ordinalFromCounts (finalHistory j [] marked.1)).known≤r := hKnow.symm ▸ hk
    rw [dif_pos hk']
    have hCast (k : ℕ) (e : k=L.length) (h : k≤r) :
        putFirstOrdinalPairs h (finiteOrdinalPairs k u)=putFirstOrdinalPairs hk P := by subst k; rfl
    exact hCast _ hKnow hk'
  have hNotNone (D : Finset (Fin r×Fin r)) :
      assembleStoppedOrdinalPairs W j r (a,D)=stoppedPrefixOrdinalPairs W j r a∪D := by
    rw [hAS]
    rfl
  have hQP : Q.image (Prod.map (finCongr hl) (finCongr hl))=
      nativeOrdinalSamplePairs G (r-L.length) d (S∩F.state.unseen) := by
    unfold Q
    rw [←read_enumeration_equiv_image]
    unfold nativeOrdinalSamplePairs
    rw [show H.toFinset=S∩F.state.unseen from toList_toFinset _]
    congr 1
  refine ⟨hK.symm ▸ hk,?_⟩
  rw [hNotNone,hPre]
  have hRelabel' := hRelabel
  dsimp only at hRelabel'
  rw [native_concat_ordinal_cast hLen,hQP] at hRelabel'
  have hChange (k : ℕ) (E : k=L.length) (h : k≤r) :
      putRemainingOrdinalPairs h (nativeOrdinalSamplePairs G (r-k) d (S∩F.state.unseen))=
        putRemainingOrdinalPairs hk (nativeOrdinalSamplePairs G (r-L.length) d (S∩F.state.unseen)) := by subst k; rfl
  rw [hChange _ hK]
  exact hRelabel'

#print axioms native_true_labelled_adjacency_at_stop
end
end JSP960.CriticalQuery.FixedSample

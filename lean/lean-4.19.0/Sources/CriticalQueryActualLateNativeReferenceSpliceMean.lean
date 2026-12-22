module

public import CriticalQueryActualLateNativeReferenceGraphAtStop
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

def nativeReadClosedWithSampleTail (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (d : V) (U : Finset V) :
    NativeVisibleClosedGraph r→FiniteLaw (Finset (Fin r×Fin r))
  | none=>nativeGraphPointLaw ∅
  | some E=>uniformlyRelabelPairs (E.2∪putRemainingOrdinalPairs (Nat.le_of_lt_succ E.1.isLt)
      (nativeOrdinalSamplePairs G (r-E.1.val) d U))

theorem native_reference_whole_graph_read_by_stopped_roster
    (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2) (hj : j≤T) (hT : T≤R.card)
    (d : V) (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j) :
    let G := referenceRosterGraph R x
    let F := referenceActionState R (fun _=>True) x j
    uniformlyRelabelPairs (nativeOrdinalSamplePairs G R.card d R)=
      nativeReadClosedWithSampleTail G R.card d (R\F.found)
        (nativeVisibleClosedGraph W K T R.card (refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)) := by
  obtain ⟨_,_,hVisible,hGraph⟩ := native_reference_labelled_adjacency_at_stop R W K T j hW hj hT d x hTF hStop
  dsimp only
  rw [hVisible]
  exact hGraph

theorem native_reference_inner_roster_literal_pairs
    (R U : Finset V) (hU : U⊆R) (x : Finset V→Bool) :
    literalInducedPairs (referenceRosterGraph R x) U=
      literalInducedPairs (referenceRosterGraph U x) U := by
  ext ab
  rcases ab with ⟨a,b⟩
  by_cases hA : a∈U <;> by_cases hB : b∈U
  · simp only [literalInducedPairs,mem_filter,Finset.mem_product]
    simp [referenceRosterGraph,hA,hB,hU hA,hU hB]
  · simp [literalInducedPairs,hB]
  · simp [literalInducedPairs,hA]
  · simp [literalInducedPairs,hA]

variable [Fintype V]

set_option maxHeartbeats 2800000 in
theorem native_reference_whole_graph_fibre_completion_mean
    (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2) (hj : j≤T) (hT : T≤R.card)
    (d : V) (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j)
    (q : ℝ) (hq : 0<q) (hq' : q<1) (f : Finset (Fin R.card×Fin R.card)→ℝ) :
    let p := bitField (E:=Finset V) q hq.le hq'.le
    let A (y : Finset V→Bool) := referenceActionTape R (fun _=>True) j y=
      referenceActionTape R (fun _=>True) j x ∧ firstLateEmpty K T (refMacroCountPath R W T y)=some j
    ∃ hPos : 0<eventProb p (fun y=>A y∧erTriangleFree R y),
    pathMean (nativeConditionalFiniteLaw p (fun y=>A y∧erTriangleFree R y) hPos)
      (fun y=>pathMean (uniformlyRelabelPairs (nativeOrdinalSamplePairs (referenceRosterGraph R y) R.card d R)) f)=
    pathMean (nativeFillClosedGraph R.card q hq hq'
      (nativeVisibleClosedGraph W K T R.card (refMacroCountPath R W T x,refMacroExactMarkPath R W T d x))) f := by
  classical
  dsimp only
  let G (y : Finset V→Bool) := referenceRosterGraph R y
  let L := refMacroDiscovered R x j
  let U := R\(referenceActionState R (fun _=>True) x j).found
  let k := R.card-L.length
  let visible (y : Finset V→Bool) :=
    nativeVisibleClosedGraph W K T R.card (refMacroCountPath R W T y,refMacroExactMarkPath R W T d y)
  let p := bitField (E:=Finset V) q hq.le hq'.le
  let A (y : Finset V→Bool) := referenceActionTape R (fun _=>True) j y=
    referenceActionTape R (fun _=>True) j x ∧ firstLateEmpty K T (refMacroCountPath R W T y)=some j
  obtain ⟨hK,hLen,hShow,hGraph⟩ := native_reference_labelled_adjacency_at_stop R W K T j hW hj hT d x hTF hStop
  change U.toList.length=k at hLen
  let e := nativeFinListEmbedding U.toList d (nodup_toList U) k hLen
  have he : (univ : Finset (Fin k)).map e=U := by
    unfold e
    rw [native_fin_list_embedding_image,toList_toFinset]
  obtain ⟨hPos,hResidue⟩ := native_reference_first_empty_fibre_tail_is_exact R W K T j k hW hj hT x hTF hStop q hq hq' e he
  refine ⟨hPos,?_⟩
  let P := nativeConditionalFiniteLaw p (fun y=>A y∧erTriangleFree R y) hPos
  let Pclosed := readEnumerationPairs (fun i : Fin L.length=>L.getD i.val d)
    (literalInducedPairs (G x) (referenceActionState R (fun _=>True) x j).found)
  let residual (y : Finset V→Bool) :=
    readEnumerationPairs e (literalInducedPairs (referenceRosterGraph U y) U)
  let F (D : Finset (Fin k×Fin k)) :=
    uniformlyRelabelPairs (putFirstOrdinalPairs hK Pclosed∪putRemainingOrdinalPairs hK D)
  have hV : visible x=some (⟨L.length,Nat.lt_succ_of_le hK⟩,putFirstOrdinalPairs hK Pclosed) := hShow
  have hFibre (y : Finset V→Bool) (hy : A y∧erTriangleFree R y) :
      uniformlyRelabelPairs (nativeOrdinalSamplePairs (G y) R.card d R)=F (residual y) := by
    have hs : (referenceActionState R (fun _=>True) y j).found=(referenceActionState R (fun _=>True) x j).found :=
      congrArg (fun w=>w.found) (reference_macro_state_prefix_of_fine_tape R j j le_rfl y x hy.1.1)
    have hVisible : visible y=visible x :=
      native_reference_closed_graph_constant_on_first_empty_fibre R W K T j hW hj hT d y x
        hy.2 hTF hy.1.2 hStop hy.1.1
    have h := native_reference_whole_graph_read_by_stopped_roster R W K T j hW hj hT d y hy.2 hy.1.2
    change uniformlyRelabelPairs (nativeOrdinalSamplePairs (G y) R.card d R)=
      nativeReadClosedWithSampleTail (G y) R.card d (R \ (referenceActionState R (fun _=>True) y j).found) (visible y) at h
    rw [hs,hVisible,hV] at h
    refine h.trans ?_
    change uniformlyRelabelPairs (putFirstOrdinalPairs hK Pclosed∪putRemainingOrdinalPairs hK
      (nativeOrdinalSamplePairs (G y) k d U))=F (residual y)
    unfold F residual nativeOrdinalSamplePairs G e nativeFinListEmbedding
    rw [native_reference_inner_roster_literal_pairs R U sdiff_subset y]
    rfl
  have hApply : pathMean P (fun y=>pathMean (uniformlyRelabelPairs (nativeOrdinalSamplePairs (G y) R.card d R)) f)=
      pathMean (nativeERResidualOrdinalLaw k q hq hq') (fun D=>pathMean (F D) f) := by
    rw [←hResidue,pathMean_mapLaw]
    unfold pathMean
    apply sum_congr rfl
    intro y _
    change P.mass y * pathMean (uniformlyRelabelPairs (nativeOrdinalSamplePairs (G y) R.card d R)) f=
      P.mass y * pathMean (F (residual y)) f
    by_cases hy : A y∧erTriangleFree R y
    · rw [hFibre y hy]
    · have h0 : P.mass y=0 := by unfold P nativeConditionalFiniteLaw tiltedMass vetoWeight; simp [hy]
      rw [h0,zero_mul,zero_mul]
  change pathMean P _=pathMean (nativeFillClosedGraph R.card q hq hq' (visible x)) f
  rw [hApply,hV]
  change _=pathMean (applyFiniteRandomKernel (nativeERResidualLabelledLaw k q hq hq') F) f
  rw [native_roll_closed_hole_mean]
  unfold nativeERResidualLabelledLaw
  rw [native_roll_closed_hole_mean]
  have hRoll (D : Finset (Fin k×Fin k)) :
      applyFiniteRandomKernel (uniformlyRelabelPairs D) F=F D :=
    native_random_tail_roll_is_absorbed hK Pclosed D
  apply congrArg (pathMean (nativeERResidualOrdinalLaw k q hq hq'))
  funext D
  rw [←native_roll_closed_hole_mean,hRoll]

#print axioms native_reference_whole_graph_fibre_completion_mean
end
end JSP960.CriticalQuery.FixedSample

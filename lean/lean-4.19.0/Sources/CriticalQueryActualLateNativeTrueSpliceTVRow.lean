module

public import CriticalQueryActualLateNativeTrueSpliceMean
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_graph_event_as_mean {A : Type*} [Fintype A] [DecidableEq A]
    (P : FiniteLaw A) (E : Finset A) :
    ∑ x∈E,P.mass x=pathMean P (fun x=>if x∈E then 1 else 0) := by
  classical
  unfold pathMean
  have h : ∀ x : A,P.mass x*(if x∈E then 1 else 0)=(if x∈E then P.mass x else 0) := by
    intro x
    by_cases hx : x∈E <;> simp [hx]
  simp_rw [h]
  rw [←sum_filter]
  simp

theorem native_roll_closed_hole_mean {X A : Type*} [Fintype X] [Fintype A]
    [DecidableEq A] (P : FiniteLaw X) (Q : X→FiniteLaw A) (f : A→ℝ) :
    pathMean (applyFiniteRandomKernel P Q) f=pathMean P (fun x=>pathMean (Q x) f) := by
  unfold applyFiniteRandomKernel
  rw [pathMean_mapLaw,pathMean_join_exact]
  rfl

def nativeEncodeExactStop (W j r : ℕ) (a : ExactLateStopTape W j r) :
    NativeVisibleClosedGraph r :=
  match a with
  | none=>none
  | some _=>
    let k := stoppedVisibleKnown W j r a
    if h : k≤r then some (⟨k,Nat.lt_succ_of_le h⟩,stoppedPrefixOrdinalPairs W j r a) else none

theorem native_visible_graph_via_encoded_stop (W K j r : ℕ) (m : CriticalExactPrefixTape W j r) :
    nativeVisibleClosedGraph W K j r m=nativeEncodeExactStop W j r (exactLateStopReadout W K j r m) := by
  unfold nativeVisibleClosedGraph stoppedClosedGraphReadout nativeEncodeExactStop
  cases h : exactLateStopReadout W K j r m with
  | none => rfl
  | some obs => dsimp only; split <;> rfl

theorem native_readout_at_genuine_stop
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r K j : ℕ) (d : V) (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hStop : firstLateEmpty K j (mapPath Prod.fst j w)=some j)
    (hK : stoppedVisibleKnown W j r (exactLateStopReadout W K j r
      (chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w))≤r) :
    let m := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w
    let a := exactLateStopReadout W K j r m
    nativeVisibleClosedGraph W K j r m=
      some (⟨stoppedVisibleKnown W j r a,Nat.lt_succ_of_le hK⟩,stoppedPrefixOrdinalPairs W j r a) ∧
    ∀ B,assembleStoppedOrdinalPairs W j r (a,B)=stoppedPrefixOrdinalPairs W j r a∪B := by
  dsimp only
  have ha := true_visible_stopped_prefix_literal G W r K j d w (Fin.last j) hStop
  simp only [Fin.val_last,take_whole_tape] at ha
  rw [native_visible_graph_via_encoded_stop]
  have hAux (a : ExactLateStopTape W j r) (hk : stoppedVisibleKnown W j r a≤r) (hn : a≠none) :
      nativeEncodeExactStop W j r a=
        some (⟨stoppedVisibleKnown W j r a,Nat.lt_succ_of_le hk⟩,stoppedPrefixOrdinalPairs W j r a) ∧
      ∀ B,assembleStoppedOrdinalPairs W j r (a,B)=stoppedPrefixOrdinalPairs W j r a∪B := by
    cases a with
    | none => exact (hn rfl).elim
    | some obs =>
      unfold nativeEncodeExactStop
      dsimp only
      rw [dite_eq_left hk]
      exact ⟨rfl,fun _=>rfl⟩
  exact hAux _ hK (by rw [ha]; simp)

set_option maxHeartbeats 2600000 in
theorem native_true_splice_row_event_diff
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W r K j : ℕ) (hr : r≤(univ : Finset V).card) (hj : j≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hw : 0<(orderedTrueTape G W j (initCanonical univ r hr)).mass w)
    (hStop : firstLateEmpty K j (mapPath Prod.fst j w)=some j)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (E : Finset (Finset (Fin r×Fin r))) :
    let T := initCanonical (univ : Finset V) r hr
    let F := orderedForwardCursor G W j T w
    let m := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w
    let f := fun B=>if B∈E then (1:ℝ) else 0
    |pathMean (retainedSliceLaw F.state.unseen F.quota F.valid)
        (fun S=>pathMean (nativeActualClosedHoleGraphRead G W r K j d w S) f)-
      pathMean (nativeFillClosedGraph r q hq h1 (nativeVisibleClosedGraph W K j r m)) f|≤
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
        (nativeERResidualLabelledLaw F.quota q hq h1) := by
  classical
  dsimp only
  let T := initCanonical (univ : Finset V) r hr
  let F := orderedForwardCursor G W j T w
  let m := chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w
  let a := exactLateStopReadout W K j r m
  let k := stoppedVisibleKnown W j r a
  let P := stoppedPrefixOrdinalPairs W j r a
  let f := fun B=>if B∈E then (1:ℝ) else 0
  obtain ⟨hk,hQuota⟩ := actual_stop_time_native_tail_quota G W r K j hr hj d hCap w hw hStop
  have hki : k≤r := hk
  have hQi : r-k=F.quota := hQuota
  obtain ⟨hM,hP⟩ := native_readout_at_genuine_stop G W r K j d w hStop hk
  change nativeVisibleClosedGraph W K j r m=some (⟨k,Nat.lt_succ_of_le hki⟩,P) at hM
  have ha := true_visible_stopped_prefix_literal G W r K j d w (Fin.last j) hStop
  simp only [Fin.val_last,take_whole_tape] at ha
  change a=some ⟨Fin.last j,m⟩ at ha
  have hp (S : Finset V) : nativeActualClosedHoleGraphRead G W r K j d w S=
      uniformlyRelabelPairs (P∪putRemainingOrdinalPairs hki (nativeOrdinalSamplePairs G (r-k) d S)) := by
    unfold nativeActualClosedHoleGraphRead
    dsimp only
    rw [dite_eq_left hk,hP]
  let A := nativeHostHoleLabelledLaw G F.state.unseen (r-k) (hQi.symm ▸ F.valid) d
  let B := nativeERResidualLabelledLaw (r-k) q hq h1
  let C (Q : Finset (Fin (r-k)×Fin (r-k))) :=
    uniformlyRelabelPairs (P∪putRemainingOrdinalPairs hki Q)
  have hReference : nativeFillClosedGraph r q hq h1 (nativeVisibleClosedGraph W K j r m)=
      applyFiniteRandomKernel B C := by rw [hM]; rfl
  have hActual : pathMean (retainedSliceLaw F.state.unseen F.quota F.valid)
      (fun S=>pathMean (nativeActualClosedHoleGraphRead G W r K j d w S) f)=
    pathMean (applyFiniteRandomKernel A C) f := by
    rw [native_roll_closed_hole_mean]
    unfold A nativeHostHoleLabelledLaw
    rw [native_roll_closed_hole_mean]
    unfold nativeHostHoleOrdinalLaw
    rw [pathMean_mapLaw]
    have hBase : retainedSliceLaw F.state.unseen F.quota F.valid=
      retainedSliceLaw F.state.unseen (r-k) (hQi.symm ▸ F.valid) := by
      have hArg (n : ℕ) (x : n=F.quota) :
        retainedSliceLaw F.state.unseen F.quota F.valid=retainedSliceLaw F.state.unseen n (x.symm ▸ F.valid) := by subst n; rfl
      exact hArg _ hQi
    rw [hBase]
    apply congrArg (pathMean (retainedSliceLaw F.state.unseen (r-k) (hQi.symm ▸ F.valid)))
    funext S
    simp only [Function.comp_apply,hp]
    have hExact (Q : Finset (Fin (r-k)×Fin (r-k))) :
      applyFiniteRandomKernel (uniformlyRelabelPairs Q) C=uniformlyRelabelPairs (P∪putRemainingOrdinalPairs hki Q) := by
      change applyFiniteRandomKernel (uniformlyRelabelPairs Q)
        (fun Z=>uniformlyRelabelPairs (P∪putRemainingOrdinalPairs hki Z))=_
      have he := native_random_tail_roll_is_absorbed hki
        (finiteOrdinalPairs k (ordinalObservedEdges W r j [] m)) Q
      have hShape : P=putFirstOrdinalPairs hki (finiteOrdinalPairs k (ordinalObservedEdges W r j [] m)) := by
        have hAux (x : ExactLateStopTape W j r) (h : stoppedVisibleKnown W j r x≤r)
            (e : x=some ⟨Fin.last j,m⟩) :
            stoppedPrefixOrdinalPairs W j r x=
              putFirstOrdinalPairs h (finiteOrdinalPairs (stoppedVisibleKnown W j r x)
                (ordinalObservedEdges W r j [] m)) := by
          subst x
          simp only [stoppedPrefixOrdinalPairs,stoppedVisibleKnown,Fin.val_last]
          change (ordinalFromCounts (finalHistory j [] m.1)).known≤r at h
          rw [dite_eq_left h]
        exact hAux a hki ha
      simpa only [hShape] using he
    rw [←hExact,native_roll_closed_hole_mean]
  change |pathMean _ (fun S=>pathMean (nativeActualClosedHoleGraphRead G W r K j d w S) f)-
    pathMean (nativeFillClosedGraph r q hq h1 (nativeVisibleClosedGraph W K j r m)) f|≤_
  rw [hActual,hReference,←native_graph_event_as_mean,←native_graph_event_as_mean]
  refine ((eventTV_of_halfMassL1 _ _ E).trans (mass_l1_common_random_kernel_contracts A B C)).trans ?_
  have hTransport (l : ℕ) (e : l=F.quota) :
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen l (e.symm ▸ F.valid) d)
        (nativeERResidualLabelledLaw l q hq h1)=
      halfMassL1 (nativeHostHoleLabelledLaw G F.state.unseen F.quota F.valid d)
        (nativeERResidualLabelledLaw F.quota q hq h1) := by subst l; rfl
  exact (hTransport _ hQi).le

#print axioms native_true_splice_row_event_diff
end
end JSP960.CriticalQuery.FixedSample

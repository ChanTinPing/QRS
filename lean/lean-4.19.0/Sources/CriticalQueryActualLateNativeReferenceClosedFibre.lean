module

public import CriticalQueryActualLateNativeReferenceTailFibre
public import CriticalQueryActualLateNativeTrueSpliceTVRow
public import CriticalQueryReferenceFIFOTapeAdjacency
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem native_reference_discovered_list_from_fine_tape
    (R : Finset V) (x y : Finset V→Bool) (j i : ℕ) (hi : i≤j)
    (h : referenceActionTape R (fun _=>True) j x=referenceActionTape R (fun _=>True) j y) :
    refMacroDiscovered R x i=refMacroDiscovered R y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h₀ := reference_macro_state_prefix_of_fine_tape R j i (i.le_succ.trans hi) x y h
    have h₁ := reference_macro_state_prefix_of_fine_tape R j (i+1) hi x y h
    have hb : refMacroBirth R x i=refMacroBirth R y i := by unfold refMacroBirth; rw [h₀,h₁]
    exact congrArg₂ List.append (ih (i.le_succ.trans hi)) hb

set_option maxHeartbeats 1500000 in
theorem native_reference_closed_readout_at_stop
    (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2) (hj : j≤T) (hT : T≤R.card)
    (d : V) (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j) :
    let F := referenceActionState R (fun _=>True) x j
    let L := refMacroDiscovered R x j
    ∃ hL : L.length≤R.card,
    nativeVisibleClosedGraph W K T R.card (refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)=
      some (⟨L.length,Nat.lt_succ_of_le hL⟩,
        putFirstOrdinalPairs hL
          (readEnumerationPairs (fun i : Fin L.length=>L.getD i.val d)
            (literalInducedPairs (referenceRosterGraph R x) F.found))) := by
  let F := referenceActionState R (fun _=>True) x j
  let L := refMacroDiscovered R x j
  let a := exactLateStopReadout W K T R.card (refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)
  let J : Fin (T+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hF : F.found⊆R := (referenceActionState_clean R (fun _=>True) x j).found
  obtain ⟨hN,hS,_⟩ := ref_macro_discovered_aligned R x j (hj.trans hT)
  have hLen : L.length≤R.card := by
    rw [←List.toFinset_card_of_nodup hN,hS]
    exact card_le_card hF
  have ha : a=some ⟨J,(refMacroCountPath R W j x,refMacroExactMarkPath R W j d x)⟩ :=
    reference_visible_stopped_prefix_literal R W K T d x J hStop
  have hK : stoppedVisibleKnown W T R.card a=L.length := reference_stop_discovered_length_is_visible R W K T d hW hT x J hStop
  let U := ordinalObservedEdges W R.card j [] (refMacroCountPath R W j x,refMacroExactMarkPath R W j d x)
  have hBound : ∀ e∈U,e.1<L.length ∧ e.2<L.length := by
    unfold U
    rw [ref_macro_mark_path_is_report_path]
    have hB := reference_critical_visible_edges_bounded R W 0 j hW (by simpa only [zero_add] using hj.trans hT) d x
    simpa only [zero_add,refMacroCountPath,referenceGraphHistory] using hB
  have hE := bounded_ordinal_edge_pullback L d hN U hBound
  have hDec := reference_critical_visible_edges_decode R W j hW (hj.trans hT) d x hTF
  dsimp only at hE hDec
  rw [←hDec] at hE
  change readEnumerationPairs (fun i : Fin L.length=>L.getD i.val d)
    (literalInducedPairs (referenceRosterGraph R x) F.found)=finiteOrdinalPairs L.length U at hE
  refine ⟨hLen,?_⟩
  rw [native_visible_graph_via_encoded_stop]
  change nativeEncodeExactStop W T R.card a=_
  have hKnown : (ordinalFromCounts (finalHistory j [] (refMacroCountPath R W j x))).known=L.length := by
    rw [ha,stoppedVisibleKnown] at hK
    exact hK
  rw [ha]
  unfold nativeEncodeExactStop stoppedVisibleKnown stoppedPrefixOrdinalPairs
  dsimp only
  have hk' : (ordinalFromCounts (finalHistory j [] (refMacroCountPath R W j x))).known≤R.card := hKnown.symm ▸ hLen
  rw [dif_pos hk',dif_pos hk']
  have hCast (k : ℕ) (e : k=L.length) (hk : k≤R.card) :
      (some (⟨k,Nat.lt_succ_of_le hk⟩,putFirstOrdinalPairs hk (finiteOrdinalPairs k U)) :
        NativeVisibleClosedGraph R.card)=
      some (⟨L.length,Nat.lt_succ_of_le hLen⟩,putFirstOrdinalPairs hLen (finiteOrdinalPairs L.length U)) := by
    subst k; rfl
  rw [hE]
  exact hCast _ hKnown hk'

set_option maxHeartbeats 1800000 in
theorem native_reference_closed_graph_constant_on_first_empty_fibre
    (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2) (hj : j≤T) (hT : T≤R.card)
    (d : V) (x y : Finset V→Bool) (hx : erTriangleFree R x) (hy : erTriangleFree R y)
    (hsx : firstLateEmpty K T (refMacroCountPath R W T x)=some j)
    (hsy : firstLateEmpty K T (refMacroCountPath R W T y)=some j)
    (h : referenceActionTape R (fun _=>True) j x=referenceActionTape R (fun _=>True) j y) :
    nativeVisibleClosedGraph W K T R.card (refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)=
      nativeVisibleClosedGraph W K T R.card (refMacroCountPath R W T y,refMacroExactMarkPath R W T d y) := by
  have hL := native_reference_discovered_list_from_fine_tape R x y j j le_rfl h
  have hS := reference_macro_state_prefix_of_fine_tape R j j le_rfl x y h
  obtain ⟨hQ,hScan,_,_⟩ := reference_visible_stop_geometry R W K T j hW hj hT x hsx
  have hTrace := (referenceActionTape_fiber R (fun _=>True) j x y).mp h
  have hEd := referenceFIFO_found_edges_determined_by_empty_tape R R.toList (R.card+1)
    (referenceActionTime R (fun _=>True) x j) x y hTrace hQ hScan
  let U := (referenceActionState R (fun _=>True) x j).found
  have hsub : U⊆R := (referenceActionState_clean R (fun _=>True) x j).found
  have hE : literalInducedPairs (referenceRosterGraph R x) U=
      literalInducedPairs (referenceRosterGraph R y) U := by
    ext B
    rcases B with ⟨v,u⟩
    by_cases hv : v∈U <;> by_cases hu : u∈U
    · by_cases he : u=v
      · subst u
        simp [literalInducedPairs,referenceRosterGraph]
      · have hVal := hEd v hv u (hsub hu) he
        simp [literalInducedPairs,referenceRosterGraph,hVal]
    · simp [literalInducedPairs,hu]
    · simp [literalInducedPairs,hv]
    · simp [literalInducedPairs,hv]
  obtain ⟨hLx,hRx⟩ := native_reference_closed_readout_at_stop R W K T j hW hj hT d x hx hsx
  obtain ⟨hLy,hRy⟩ := native_reference_closed_readout_at_stop R W K T j hW hj hT d y hy hsy
  rw [hRx,hRy]
  have hE' : literalInducedPairs (referenceRosterGraph R x) (referenceActionState R (fun _=>True) x j).found=
      literalInducedPairs (referenceRosterGraph R y) (referenceActionState R (fun _=>True) y j).found := by
    rw [←hS]
    exact hE
  rw [hE']
  have hTransport (U : Finset (V×V)) (A B : List V) (e : A=B) (hA : A.length≤R.card) (hB : B.length≤R.card) :
      (some (⟨A.length,Nat.lt_succ_of_le hA⟩,
        putFirstOrdinalPairs hA (readEnumerationPairs (fun i : Fin A.length=>A.getD i.val d) U)) :
            NativeVisibleClosedGraph R.card)=
      some (⟨B.length,Nat.lt_succ_of_le hB⟩,
        putFirstOrdinalPairs hB (readEnumerationPairs (fun i : Fin B.length=>B.getD i.val d) U)) := by subst B; rfl
  exact hTransport _ _ _ hL hLx hLy

#print axioms native_reference_closed_graph_constant_on_first_empty_fibre
end
end JSP960.CriticalQuery.FixedSample

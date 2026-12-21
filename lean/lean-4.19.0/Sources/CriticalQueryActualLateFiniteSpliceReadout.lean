module

public import CriticalQueryActualLateFiniteGraphAssembly
public import CriticalQueryActualLateReferenceStoppedResidual
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1200000 in
theorem true_critical_finite_spliced_readout
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (W r K j : ℕ) (hr : r≤(univ : Finset V).card) (hj : j≤r) (d : V)
    (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (S : Finset V) (hS : S∈(univ : Finset V).powersetCard r)
    (w : Path (IntegerAction W×OrderedArrival W V) j)
    (hw : 0<(orderedSampleTape G W S j (initCanonical univ r hr)).mass w)
    (hStop : firstLateEmpty K j (mapPath Prod.fst j w)=some j) :
    let T := initCanonical (univ : Finset V) r hr
    let F := orderedForwardCursor G W j T w
    let L := chronologicalOrderedBirths (finalHistory j [] w)
    let R := (S∩F.state.unseen).toList
    let U := ordinalObservedEdges W r j [] (chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w)
    let f := fun i : Fin L.length=>L.getD i.val d
    let g := fun i : Fin R.length=>R.getD i.val d
    readEnumerationPairs (Sum.elim f g) (literalInducedPairs G S)=concatenateDisjointPairs
      (finiteOrdinalPairs L.length U) (readEnumerationPairs g (literalInducedPairs G R.toFinset)) := by
  let T := initCanonical (univ : Finset V) r hr
  let F := orderedForwardCursor G W j T w
  let L := chronologicalOrderedBirths (finalHistory j [] w)
  let R := (S∩F.state.unseen).toList
  let U := ordinalObservedEdges W r j [] (chronologicalMarkedReadout (actualLateMaskMarkSet G W r 0 0 d) j [] w)
  have hW : 0<(orderedTrueTape G W j T).mass w :=
    actual_ordered_sample_positive_implies_true_positive G T W j hCap S hS w hw
  have hTrue := hW
  have hLaw := ordered_true_tape_is_path_law G T W j []
  change orderedTrueTape G W j T=_ at hLaw
  rw [hLaw] at hTrue
  have hInit := true_ordered_ordinal_initial G W r hr d
  have hEarly : ([] : List (IntegerAction W×OrderedArrival W V)).length+j≤r:=by simpa only [List.length_nil,zero_add] using hj
  have hU : ∀ e∈U,e.1<L.length ∧ e.2<L.length :=
    true_critical_visible_edges_bounded G T W r j d [] hInit hEarly hCap w hTrue
  have hE := true_critical_visible_edges_decode G T W r j d [] hInit hEarly hCap w hTrue
  obtain ⟨hEmpty,hL,hProc,_,_⟩:=true_visible_stop_exact_geometry G W r K j hr hj d hCap w hW hStop
  change active F.state.queue=[] at hEmpty
  have hK : T.quota=(S∩T.state.unseen).card := by
    change r=(S∩univ).card
    rw [inter_univ,(mem_powersetCard.mp hS).2]
  have hI := initial_invariant G univ S (subset_univ _)
  obtain ⟨hRun,hLive,_⟩:=ordered_sample_true_recorded G S W j T hI hK hCap w hw
  have hP := (hRun.decode G S hTF hI).2.1
  have h0 : knownRetained T.state=∅ := by simp [T,initCanonical,knownRetained,initialState,oldActive,active]
  rw [h0,show literalInducedPairs G ∅=∅ by simp [literalInducedPairs],empty_union] at hP
  have hKnew : knownRetained F.state=L.toFinset := by
    simp only [knownRetained,oldActive,hEmpty,List.toFinset_nil,union_empty]
    exact hProc.symm
  have hP' : literalInducedPairs G L.toFinset=exactTapeEdges (orderedExactRecording G W j T w) := by
    rwa [←hKnew]
  have hCross : ∀ a∈L.toFinset,∀ b∈R.toFinset,¬G.Adj a b := by
    rw [←hKnew,show R.toFinset=S∩F.state.unseen from toList_toFinset _,
      ←retained_sdiff_known_eq_unseen_at_empty G S F.state hLive hEmpty]
    exact true_fifo_no_cross_at_empty G S F.state hLive hEmpty
  have hR := (true_stopped_sample_roster_concatenation G W r K j hr hj d hCap S hS w hw hStop).2.2.1
  change (L++R).toFinset=S at hR
  rw [List.toFinset_append] at hR
  exact read_spliced_ordinal_parts G S L R d hL hR U hU (hP'.trans hE.symm) hCross

set_option maxHeartbeats 1000000 in
omit [Fintype V] in
theorem reference_critical_finite_spliced_readout
    (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2) (hj : j≤T) (hT : T≤R.card)
    (d : V) (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j) :
    let G := referenceRosterGraph R x
    let F := referenceActionState R (fun _=>True) x j
    let L := refMacroDiscovered R x j
    let B := (R\F.found).toList
    let U := ordinalObservedEdges W R.card j [] (refMacroCountPath R W j x,refMacroExactMarkPath R W j d x)
    let f := fun i : Fin L.length=>L.getD i.val d
    let g := fun i : Fin B.length=>B.getD i.val d
    readEnumerationPairs (Sum.elim f g) (literalInducedPairs G R)=concatenateDisjointPairs
      (finiteOrdinalPairs L.length U) (readEnumerationPairs g (literalInducedPairs G B.toFinset)) := by
  let G := referenceRosterGraph R x
  let F := referenceActionState R (fun _=>True) x j
  let L := refMacroDiscovered R x j
  let B := (R\F.found).toList
  let U := ordinalObservedEdges W R.card j [] (refMacroCountPath R W j x,refMacroExactMarkPath R W j d x)
  have hh := hj.trans hT
  obtain ⟨hN,hL,_⟩:=ref_macro_discovered_aligned R x j hh
  change L.toFinset=F.found at hL
  have hBound : ∀ e∈U,e.1<L.length ∧ e.2<L.length := by
    change ∀ e∈ordinalObservedEdges W R.card j [] (refMacroCountPath R W j x,refMacroExactMarkPath R W j d x),_
    rw [ref_macro_mark_path_is_report_path]
    have hB := reference_critical_visible_edges_bounded R W 0 j hW (by simpa only [zero_add] using hh) d x
    simpa only [zero_add,refMacroCountPath,referenceGraphHistory] using hB
  have hPrefix := reference_critical_visible_edges_decode R W j hW hh d x hTF
  have hC := referenceActionState_clean R (fun _=>True) x j
  obtain ⟨hQ,hScan,_,_⟩:=reference_visible_stop_geometry R W K T j hW hj hT x hStop
  have hF := referenceFIFO_no_cross_after_empty_queue R R.toList (R.card+1)
    (referenceActionTime R (fun _=>True) x j) x refFIFOStart refFIFO_start_inventory
      (refFIFO_start_edges R x) hQ hScan
  have hCross : ∀ a∈L.toFinset,∀ b∈B.toFinset,¬G.Adj a b := by
    rw [hL,show B.toFinset=R\F.found from toList_toFinset _]
    intro a ha b hb hAdj
    have ht : x {a,b}=true:=hAdj.2.2.2
    rw [hF a ha b hb] at ht
    contradiction
  have hRoster : L.toFinset∪B.toFinset=R := by
    rw [hL,show B.toFinset=R\F.found from toList_toFinset _,union_sdiff_of_subset hC.found]
  exact read_spliced_ordinal_parts G R L B d hN hRoster U hBound (hL.symm ▸ hPrefix) hCross

#print axioms true_critical_finite_spliced_readout
#print axioms reference_critical_finite_spliced_readout
end
end JSP960.CriticalQuery.FixedSample

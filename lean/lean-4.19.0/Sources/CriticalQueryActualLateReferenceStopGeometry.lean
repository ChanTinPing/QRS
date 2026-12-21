module

public import CriticalQueryActualLateReferenceOrdinalEdges
public import CriticalQueryActualLateTrueStoppedGeometry
public import CriticalQueryReferenceFIFOFullKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem report_path_take_prefix {X A : Type*} (out : ℕ→X→A) (x : X) (n j k : ℕ) (hj : j≤n) :
    takeTape n j hj (referenceGraphReportPath out n k x)=referenceGraphReportPath out j k x := by
  induction n generalizing j k with
  | zero =>
    have h : j=0:=by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      exact Prod.ext rfl (ih j (k+1) (Nat.le_of_succ_le_succ hj))

theorem report_prefix_history_at_zero {X A : Type*} (out : ℕ→X→A) (x : X) (n : ℕ) :
    finalHistory n [] (referenceGraphReportPath out n 0 x)=referenceGraphHistory out n x := by
  have h (n j : ℕ) :
      finalHistory n (referenceGraphHistory out j x) (referenceGraphReportPath out n j x)=
        referenceGraphHistory out (j+n) x := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      change finalHistory n (referenceGraphHistory out (j+1) x) (referenceGraphReportPath out n (j+1) x)=_
      rw [ih (j+1),show j+1+n=j+(n+1) by omega]
  simpa only [referenceGraphHistory,zero_add] using h n 0

omit [Fintype V] in
theorem reference_visible_stop_geometry (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2)
    (hj : j≤T) (hT : T≤R.card) (x : Finset V→Bool)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j) :
    let F := referenceActionState R (fun _=>True) x j
    F.queue=[] ∧ F.scan=none ∧ K≤F.processed.card ∧ F.found=F.processed := by
  let F := referenceActionState R (fun _=>True) x j
  let H := referenceGraphHistory (physicalReferenceCountStep R W) j x
  have hP : firstLateEmpty K j (refMacroCountPath R W j x)=some j := by
    have hE := (first_late_empty_prefix_property K T j hj (refMacroCountPath R W T x)).mp hStop
    simpa only [refMacroCountPath,report_path_take_prefix] using hE
  have hG := first_late_empty_endpoint_geometry K j (refMacroCountPath R W j x) hP
  dsimp only at hG
  rw [refMacroCountPath,report_prefix_history_at_zero,ref_macro_pop_count R W x j (hj.trans hT)] at hG
  have hAl := (ordinary_reference_count_state_aligned R x W j hW (hj.trans hT)).1
  change F.queue.length=(ordinalFromCounts H).queue.length at hAl
  have hQ : F.queue=[] := List.length_eq_zero_iff.mp (by rw [hAl,hG.2]; rfl)
  have hC := referenceActionState_clean R (fun _=>True) x j
  refine ⟨hQ,hC.scan,hG.1,?_⟩
  have he : F.found=F.processed∪F.queue.toFinset := hC.all
  simpa only [hQ,List.toFinset_nil,union_empty] using he

omit [Fintype V] in
theorem reference_visible_stopped_graph_splice (R : Finset V) (W K T j : ℕ) (hW : R.card≤W+2)
    (hj : j≤T) (hT : T≤R.card) (d : V) (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j) :
    let G := referenceRosterGraph R x
    let F := referenceActionState R (fun _=>True) x j
    let L := refMacroDiscovered R x j
    let B := ordinalObservedEdges W R.card j [] (refMacroCountPath R W j x,refMacroExactMarkPath R W j d x)
    literalInducedPairs G R=
      B.image (Prod.map (fun i=>L.getD i d) (fun i=>L.getD i d))∪literalInducedPairs G (R\F.found) := by
  let G := referenceRosterGraph R x
  let F := referenceActionState R (fun _=>True) x j
  let n := referenceActionTime R (fun _=>True) x j
  have hC := referenceActionState_clean R (fun _=>True) x j
  obtain ⟨hQ,hScan,_,_⟩:=reference_visible_stop_geometry R W K T j hW hj hT x hStop
  have hc := referenceFIFO_no_cross_after_empty_queue R R.toList (R.card+1) n x refFIFOStart
    refFIFO_start_inventory (refFIFO_start_edges R x) hQ hScan
  have hCut : ∀ v∈F.found,∀ u∈R\F.found,¬G.Adj v u := by
    intro v hv u hu hAdj
    have he : x {v,u}=true := hAdj.2.2.2
    rw [hc v hv u hu] at he
    contradiction
  dsimp only
  rw [literalInducedPairs_cut G R F.found hC.found hCut,reference_critical_visible_edges_decode R W j hW (hj.trans hT) d x hTF]

#print axioms reference_visible_stop_geometry
#print axioms reference_visible_stopped_graph_splice
end
end JSP960.CriticalQuery.FixedSample

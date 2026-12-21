module

public import CriticalQueryActualLateNativeReferenceCyclicCondition
public import CriticalQueryTrueResidualForestActualRosterAcyclicVeto
@[expose] public section

/-! An exact joint-atom mass for the labelled cyclic key and the
acyclic complement of the actual ER|TF remainder. The two factors
are independent raw Bernoulli edge sets before the one global veto. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section

set_option maxHeartbeats 2400000 in
theorem native_reference_cyclic_atom_acyclic_factor
    (r : ℕ) (K : Finset ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (w : Finset (Fin r)→Bool) (hw : erTriangleFree (univ : Finset (Fin r)) w) :
    let C := nativeLabelledCycleKey r K (nativeReferenceCycleBitsRead r w)
    let U := (univ : Finset (Fin r))\C.1
    let S := U.powersetCard 2
    let Q := nativeERResidualLabelledLaw r q hq h1
    let A := fun E=>nativeLabelledCycleKey r K E=C ∧ nativeCycleOutsideAcyclic r C E
    let raw := bitField (E:=Finset (Fin r)) q hq.le h1.le
    let interior := bitField (E:=↥S) q hq.le h1.le
    let exterior := bitField (E:={e : Finset (Fin r) // e∉S}) q hq.le h1.le
    eventProb Q A=
      eventProb interior (fun y=>(forestRosterBitGraph U y).IsAcyclic) *
      eventProb exterior (native_reference_closed_pins univ C.1 w) /
      eventProb raw (erTriangleFree univ) := by
  classical
  intro C U S Q A raw interior exterior
  let Z := native_reference_closed_pins (univ : Finset (Fin r)) C.1 w
  let F := fun y : ↥S→Bool=>(forestRosterBitGraph U y).IsAcyclic
  let read := nativeReferenceCycleBitsRead r
  have hQ : Q=mapLaw (criticalReferenceTFLaw univ q hq h1) read :=
    native_er_uniform_relabel_is_same_TF_law r q hq h1
  have hC := native_reference_closed_pins_at_key r K w
  have hEq (x : Finset (Fin r)→Bool) : A (read x)↔Z (fun e=>x e.val)∧F (fun e=>x e.val) :=
    native_reference_acyclic_key_fibre_bits r K w x
  have hTF (x : Finset (Fin r)→Bool) (hz : Z (fun e=>x e.val)) (hf : F (fun e=>x e.val)) :
      erTriangleFree univ x := by
    have ⟨hClosed,hHead⟩ := native_reference_closed_pins_geometry univ C.1 (subset_univ _) w x
      (erTriangleFree_mono (subset_univ C.1) w hw) hC hz
    have hIn : erTriangleFree U (nativeExtendRosterEdgeBits U (fun e=>x e.val)) :=
      by
        have hh := forest_roster_acyclic_veto U (fun e=>x e.val) hf
        convert hh using 4
    have hEq := erTriangleFree_congr_inside U x _ (native_extend_roster_matches_edge_bits U x)
    exact (triangle_free_split_closed univ C.1 x hClosed).mpr ⟨hHead,hEq.mpr hIn⟩
  have hZ : (fun x=>erTriangleFree univ x∧A (read x))=
      (fun x=>F (fun e=>x e.val)∧Z (fun e=>x e.val)) := by
    funext x
    refine propext ?_
    rw [hEq]
    exact ⟨fun h=>⟨h.2.2,h.2.1⟩,fun h=>⟨hTF x h.2 h.1,h.2,h.1⟩⟩
  rw [hQ,native_eventProb_mapLaw_pullback,native_reference_TF_event_ratio]
  change eventProb raw (fun x=>erTriangleFree univ x∧A (read x))/
    eventProb raw (erTriangleFree univ)=eventProb interior F*eventProb exterior Z/eventProb raw (erTriangleFree univ)
  rw [hZ]
  exact congrArg (fun z=>z/eventProb raw (erTriangleFree univ))
    (eventProb_bit_split S q hq.le h1.le F Z)

#print axioms native_reference_cyclic_atom_acyclic_factor
end
end JSP960.CriticalQuery.FixedSample


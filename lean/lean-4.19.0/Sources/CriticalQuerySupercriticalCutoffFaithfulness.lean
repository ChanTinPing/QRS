module

public import CriticalQuerySupercriticalLiteralLayerClock
public import CriticalQuerySeededReferenceOrdinal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem native_seeded_cap_no_overflow_state
    (R : Finset V) (roots : List V) (T : ℕ) (x : Finset V→Bool) (H : ℕ)
    (hT : (seededReferenceState R roots (seededReferenceCapGate T) x H).found.card≤T) :
    seededReferenceState R roots (seededReferenceCapGate T) x H=
      seededReferenceState R roots (fun _=>True) x H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    have hNow : (seededReferenceState R roots (seededReferenceCapGate T) x H).found.card≤T :=
      (card_le_card (native_seeded_found_mono R roots (seededReferenceCapGate T) x (Nat.le_succ H))).trans hT
    let s := seededReferenceState R roots (seededReferenceCapGate T) x H
    have hg : seededReferenceCapGate T s := hNow
    have he : seededReferenceAdvance R (seededReferenceCapGate T) s=seededReferenceAdvance R (fun _=>True) s := by
      simp only [seededReferenceAdvance,hg,true_and]
    have hs := ih hNow
    rw [seededReferenceState_next,seededReferenceState_next]
    change (seededReferenceFIFO R).run x (seededReferenceAdvance R (seededReferenceCapGate T) s) s=
      (seededReferenceFIFO R).run x (seededReferenceAdvance R (fun _=>True) (seededReferenceState R roots (fun _=>True) x H)) _
    rw [←hs]
    exact congrArg (fun j=>(seededReferenceFIFO R).run x j s) he

theorem native_seeded_actual_count_known
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (T W H : ℕ) (hW : R.card≤W+2) (x : Finset V→Bool) (d : V) :
    let g := seededReferenceCapGate (V:=V) T
    let O := seededReferenceCountStep R roots g W
    let tr := referenceGraphReportPath O H 0 x
    seededReferenceKnown roots.length W (finalHistory H [] tr)=
      (seededReferenceState R roots g x H).found.card := by
  dsimp only
  let g := seededReferenceCapGate (V:=V) T
  let O := seededReferenceCountStep R roots g W
  let h := referenceGraphHistory O H x
  let L := seededReferenceDiscovery R roots g x H
  obtain ⟨hLen,_,_,_⟩ := seeded_reference_ordinal_parent_decode R roots hRoots hND T W hW x H d
  obtain ⟨hN,hF,_,_,_⟩ := seeded_reference_discovery_invariant R roots hRoots hND g x H
  change (nativePGWFrame roots.length W h).known=L.length at hLen
  have hFrame (a : List (IntegerAction W)) :
      (nativePGWFrame roots.length W a).known=seededReferenceKnown roots.length W a := by
    induction a with
    | nil => rfl
    | cons z a ih =>
      rw [native_pgw_frame_cons]
      cases z with
      | none => exact ih
      | some u =>
        change (nativePGWFrame roots.length W a).known+u.val=seededReferenceKnown roots.length W a+u.val
        rw [ih]
  have hH : forestPlantedOrdinalFromTape roots.length W H (referenceGraphReportPath O H 0 x)=
        nativePGWFrame roots.length W h := seeded_reference_frame_from_graph_tape W roots.length O H x
  change nativePGWFrame roots.length W (finalHistory H [] (referenceGraphReportPath O H 0 x))=_ at hH
  rw [←hFrame,congrArg ForestPlantedOrdinalFrame.known hH,hLen,←List.toFinset_card_of_nodup hN,hF]

#print axioms native_seeded_cap_no_overflow_state
#print axioms native_seeded_actual_count_known
end
end JSP960.CriticalQuery.FixedSample


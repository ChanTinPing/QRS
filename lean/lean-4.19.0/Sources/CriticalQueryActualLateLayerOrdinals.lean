module

public import CriticalQueryActualLateCountReflection
public import CriticalQueryFIFOCohorts
public import CriticalQueryActualOrdinalSuffix
@[expose] public section

/-! An entire cohort queue, with genuine layer clock, is computable
from the prescribed count script. Its stable ordinal names match the
older flattened ordinal abstraction. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section

structure LayerOrdinalFIFO where
  known : ℕ
  queue : Queue ℕ

def layerOrdinalStep {W : ℕ} (C : LayerOrdinalFIFO) : IntegerAction W→LayerOrdinalFIFO
  | none => ⟨C.known+1,afterRestart 0 C.known⟩
  | some k => ⟨C.known+k.val,afterPop C.queue (List.range' C.known k.val)⟩

def layerOrdinalFromCounts {W : ℕ} : List (IntegerAction W)→LayerOrdinalFIFO
  | [] => ⟨0,⟨0,[],[]⟩⟩
  | a::h => layerOrdinalStep (layerOrdinalFromCounts h) a

theorem layer_ordinal_empty_iff (C : LayerOrdinalFIFO) : active C.queue=[] ↔
      C.queue.current=[] ∧ C.queue.next=[] := by
  simp [active]

theorem layer_ordinal_matches_flat_on_good {W : ℕ} (C : ℕ)
    (h : List (IntegerAction W)) (hAct : ordinalCountListGood C h) :
    let A := ordinalFromCounts h
    let L := layerOrdinalFromCounts h
    L.known=A.known ∧ active L.queue=A.queue ∧
      (L.queue.current=[]→L.queue.next=[]) := by
  induction h with
  | nil => simp [ordinalFromCounts,layerOrdinalFromCounts,active]
  | cons a h ih =>
    let A := ordinalFromCounts h
    let L := layerOrdinalFromCounts h
    obtain ⟨hK,hQ,hEmp⟩:=ih hAct.1
    change L.known=A.known at hK
    change active L.queue=A.queue at hQ
    change (L.queue.current=[]→L.queue.next=[]) at hEmp
    have hG := hAct.2
    change ordinalCountActionGood A C a at hG
    cases a with
    | none =>
      change _=_ ∧ _=_ ∧ _
      simp [layerOrdinalFromCounts,ordinalFromCounts,layerOrdinalStep,ordinalStep,afterRestart,active,L,A,hK]
    | some j =>
      have hNe : L.queue.current≠[] := by
        intro he
        exact hG.1 (hQ ▸ (layer_ordinal_empty_iff L).mpr ⟨he,hEmp he⟩)
      obtain ⟨x,xs,hL⟩ := List.exists_cons_of_ne_nil hNe
      change L.known+j.val=A.known+j.val ∧
        active (afterPop L.queue (List.range' L.known j.val))=(A.queue.tail++List.range' A.known j.val) ∧
        ((afterPop L.queue (List.range' L.known j.val)).current=[]→
          (afterPop L.queue (List.range' L.known j.val)).next=[])
      refine ⟨by rw [hK],by rw [fifo_exact_pop _ _ hNe,hQ,hK],?_⟩
      cases xs <;> simp [afterPop,hL]

theorem matches_layer_ordinal_cons_generation {W : ℕ} (k : Fin (W+3))
    (h : List (IntegerAction W)) (x : ℕ) (xs : List ℕ)
    (hQ : (layerOrdinalFromCounts h).queue.current=x::xs) :
    (layerOrdinalFromCounts (some k::h)).queue.generation =
      (layerOrdinalFromCounts h).queue.generation+(if xs=[] then 1 else 0) := by
  cases xs <;> simp [layerOrdinalFromCounts,layerOrdinalStep,afterPop,hQ]

#print axioms layer_ordinal_matches_flat_on_good
end
end JSP960.CriticalQuery.FixedSample

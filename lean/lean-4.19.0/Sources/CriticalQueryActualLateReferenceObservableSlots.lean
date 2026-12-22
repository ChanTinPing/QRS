module

public import CriticalQueryActualLateReferenceSlotOrdinal
public import CriticalQueryActualLateCountCalendar
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

def refMacroTrace (R : Finset V) (K : ℕ) (x : Finset V→Bool) : List (Finset V×Bool) :=
  (referenceBirthOnlyFIFO R R.toList (R.card+1)).readTrace x (K*(R.card+1)) refFIFOStart

theorem ref_macro_trace_preserves_ranks (R : Finset V) (K : ℕ) (x y : Finset V→Bool)
    (h : refMacroTrace R K x=refMacroTrace R K y) :
    (∀ i<K,refMacroBirth R x i=refMacroBirth R y i) ∧
      ∀ i≤K,refMacroDiscovered R x i=refMacroDiscovered R y i := by
  have hB (i : ℕ) (hi : i<K) : refMacroBirth R x i=refMacroBirth R y i := by
    unfold refMacroBirth
    rw [(reference_birth_trace_macro_state R x y K h i hi.le).2,
      (reference_birth_trace_macro_state R x y K h (i+1) hi).2]
  refine ⟨hB,?_⟩
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    change refMacroDiscovered R x i++refMacroBirth R x i=
      refMacroDiscovered R y i++refMacroBirth R y i
    rw [ih (i.le_succ.trans hi),hB i hi]

theorem ref_macro_count_from_birth_list (R : Finset V) (W : ℕ) (hW : R.card≤W+2)
    (x : Finset V→Bool) (i : ℕ) (hi : i<R.card) :
    let s := referenceActionState R (fun _=>True) x i
    let l := (refMacroBirth R x i).length
    physicalReferenceCountStep R W i x=
      if s.queue=[] then none else some ⟨min (W+2) l,(min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩ := by
  let s := referenceActionState R (fun _=>True) x i
  let l := (refMacroBirth R x i).length
  change physicalReferenceIntegerCount R W s x=_
  cases hQ : s.queue with
  | nil => simp [physicalReferenceIntegerCount,hQ]
  | cons v L =>
    let m : Fin (W+3) := ⟨min (W+2) ((R\s.found).filter (fun u=>x {v,u}=true)).card,
      (min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩
    have hm : physicalReferenceCountStep R W i x=some m := by
      change s.queue.head?.map _=_
      rw [hQ,List.head?_cons]
      rfl
    have hl : l=m.val := (ref_macro_row_nonroot_size R W hW x i hi m hm).1
    change physicalReferenceCountStep R W i x=_
    rw [hm]
    simp only [List.cons_ne_nil,ite_false]
    apply congrArg some
    apply Fin.ext
    change m.val=min (W+2) l
    rw [hl]
    exact (min_eq_right (Nat.le_of_lt_succ m.isLt)).symm

theorem ref_macro_trace_preserves_counts (R : Finset V) (W K : ℕ) (hW : R.card≤W+2)
    (hK : K≤R.card) (x y : Finset V→Bool)
    (h : refMacroTrace R K x=refMacroTrace R K y) (i : ℕ) (hi : i<K) :
    physicalReferenceCountStep R W i x=physicalReferenceCountStep R W i y := by
  rw [ref_macro_count_from_birth_list R W hW x i (hi.trans_le hK),
      ref_macro_count_from_birth_list R W hW y i (hi.trans_le hK),
      (reference_birth_trace_macro_state R x y K h i hi.le).2,
      (ref_macro_trace_preserves_ranks R K x y h).1 i hi]

theorem reference_graph_path_pointwise {X C : Type*} (out : ℕ→X→C) (n k : ℕ) (x : X)
    (i : Fin n) : frozenPathAt n (referenceGraphReportPath out n k x) i=out (k+i.val) x := by
  induction n generalizing k with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [frozenPathAt,referenceGraphReportPath]
    · change frozenPathAt n (referenceGraphReportPath out n (k+1) x) j=out (k+(j.val+1)) x
      rw [ih,show k+1+j.val=k+(j.val+1) by omega]

theorem ref_graph_path_as_count_script {X C : Type*} (out : ℕ→X→C) (n : ℕ) (x : X) :
    referenceGraphReportPath out n 0 x=chronologicalFixedCounts (fun j=>out j x) n := by
  apply frozen_path_eq_of_pointwise
  intro i
  rw [reference_graph_path_pointwise,chronological_count_path_at,zero_add]

theorem chronological_script_as_reference_history {C : Type*} (c : ℕ→C) (n : ℕ) :
    finalHistory n [] (chronologicalFixedCounts c n)=referenceGraphHistory (fun i (_ : Unit)=>c i) n () := by
  have hS (m : ℕ) (p : List C) (w : Path C m) (a : C) :
      finalHistory (m+1) p (snocMarkPath m w a)=a::finalHistory m p w := by
    induction m generalizing p with
    | zero => rfl
    | succ m ih => exact ih (w.1::p) w.2
  induction n with
  | zero => rfl
  | succ n ih =>
    change finalHistory (n+1) [] (snocMarkPath n (chronologicalFixedCounts c n) (c n))=
      c n::referenceGraphHistory (fun i (_ : Unit)=>c i) n ()
    rw [hS,ih]

theorem matching_actual_reference_mask (R : Finset V) (W K : ℕ) (x : Finset V→Bool)
    (a : Path (IntegerAction W) K)
    (ha : referenceGraphReportPath (physicalReferenceCountStep R W) K 0 x=a)
    (i : ℕ) (hi : i<K) :
    let c := finiteCountCalendar K a
    refMacroSlotSet R W x i=lateOrdinalSurplusMask R.card 0 0 (finalHistory i [] (chronologicalFixedCounts c i)) (c i) := by
  let O := physicalReferenceCountStep R W
  let c := finiteCountCalendar K a
  have hEq (j : ℕ) (hj : j<K) : c j=O j x := by
    unfold c finiteCountCalendar
    rw [dite_eq_left hj,←ha,reference_graph_path_pointwise,zero_add]
  have hH : finalHistory i [] (chronologicalFixedCounts c i)=referenceGraphHistory O i x := by
    rw [chronological_script_as_reference_history]
    induction i with
    | zero => rfl
    | succ i ih =>
      change c i::referenceGraphHistory (fun j (_ : Unit)=>c j) i ()=
        O i x::referenceGraphHistory O i x
      rw [hEq i (i.le_succ.trans_lt hi),ih (i.le_succ.trans_lt hi)]
  change lateOrdinalSurplusMask R.card 0 0 (referenceGraphHistory O i x) (O i x)=
    lateOrdinalSurplusMask R.card 0 0 (finalHistory i [] (chronologicalFixedCounts c i)) (c i)
  rw [hH,hEq i hi]

#print axioms ref_macro_trace_preserves_counts
#print axioms matching_actual_reference_mask
end
end JSP960.CriticalQuery.FixedSample


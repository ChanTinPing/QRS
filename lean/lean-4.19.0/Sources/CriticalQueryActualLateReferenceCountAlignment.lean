module

public import CriticalQueryActualLateReferencePhysicalCount
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ordinary_reference_processed_le_actions (R : Finset V) (x : Finset V→Bool) (i : ℕ) :
    (referenceActionState R (fun _=>True) x i).processed.card ≤ i := by
  let g : RefFIFOState V→Prop := fun _=>True
  induction i with
  | zero => simp [referenceActionState,referenceActionTime,AnchoredExposure.run,refFIFOStart]
  | succ i ih =>
    let s := referenceActionState R g x i
    let t := referenceActionState R g x (i+1)
    change s.processed.card ≤ i at ih
    change t.processed.card ≤ i+1
    by_cases h : g s ∧ s.processed.card<R.card
    · have hc := referenceActionState_clean R g x i
      rw [show t=(referenceFullFIFO R).run x (referenceActionAdvance R g s) s from
        referenceActionState_next R g x i]
      cases hQ : s.queue with
      | nil =>
        have hh := (refFIFO_prep_queue R x s hc h.2).2.1
        rw [show referenceActionAdvance R g s=referencePreRowTime s from by
          simp [referenceActionAdvance,h,referencePreRowTime,hQ]]
        rw [show referenceFullFIFO R=referenceFIFO R R.toList (R.card+1) from rfl,hh]
        exact ih.trans (Nat.le_succ i)
      | cons v L =>
        have hh := (refFIFO_batch_finish_clean R x s hc v L hQ).2.1
        rw [show referenceActionAdvance R g s=R.card+1 from by simp [referenceActionAdvance,h,hQ]]
        rw [show referenceFullFIFO R=referenceFIFO R R.toList (R.card+1) from rfl,hh]
        exact Nat.succ_le_succ ih
    · rw [show t=s from referenceActionState_freeze R g x i h]
      exact ih.trans (Nat.le_succ i)

omit [Fintype V] in
theorem ordinary_reference_count_state_aligned (R : Finset V) (x : Finset V→Bool)
    (W i : ℕ) (hW : R.card≤W+2) (hi : i≤R.card) :
    let s := referenceActionState R (fun _=>True) x i
    let h := referenceGraphHistory (physicalReferenceCountStep R W) i x
    s.queue.length=(ordinalFromCounts h).queue.length ∧
      s.found.card=(ordinalFromCounts h).known := by
  let out := physicalReferenceCountStep R W
  let g : RefFIFOState V→Prop := fun _=>True
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    let s := referenceActionState R g x i
    let t := referenceActionState R g x (i+1)
    let a := ordinalFromCounts (referenceGraphHistory out i x)
    have hI : s.queue.length=a.queue.length ∧ s.found.card=a.known := ih (i.le_succ.trans hi)
    have hr : g s ∧ s.processed.card<R.card :=
      ⟨True.intro,(ordinary_reference_processed_le_actions R x i).trans_lt (Nat.lt_of_succ_le hi)⟩
    change t.queue.length=(ordinalStep a (out i x)).queue.length ∧ t.found.card=(ordinalStep a (out i x)).known
    cases hQ : s.queue with
    | nil =>
      have hn := referenceAction_root_coordinates R g x i hr hQ
      have he : out i x=none := by simp [out,physicalReferenceCountStep,physicalReferenceIntegerCount,show (referenceActionState R (fun _=>True) x i).queue=[] from hQ]
      rw [he]
      change t.queue.length=1 ∧ t.found.card=a.known+1
      exact ⟨congrArg Prod.fst hn,(congrArg Prod.snd hn).trans (congrArg (fun n=>n+1) hI.2)⟩
    | cons v L =>
      let B := ((R\s.found).filter (fun u=>x {v,u}=true)).card
      have hB : B≤W+2 := (card_le_card (filter_subset _ _)).trans ((card_le_card sdiff_subset).trans hW)
      let k : Fin (W+3) := ⟨B,Nat.lt_succ_of_le hB⟩
      have he : out i x=some k := by
        unfold out physicalReferenceCountStep physicalReferenceIntegerCount
        change s.queue.head?.map _=_
        simp only [hQ,List.head?_cons,Option.map_some]
        change some _=some _
        apply congrArg some
        apply Fin.ext
        exact min_eq_right hB
      have hn := referenceAction_pop_coordinates R g x i hr v L hQ
      rw [he]
      have hl : a.queue.tail.length=a.queue.length-1 := by cases a.queue <;> rfl
      constructor
      · calc
          _ = s.queue.length-1+B := congrArg Prod.fst hn
          _ = _ := by simp only [ordinalStep,List.length_append,List.length_range',hl,hI.1,k]
      · exact (congrArg Prod.snd hn).trans (congrArg (fun z=>z+B) hI.2)

omit [Fintype V] in
theorem ordinary_reference_count_kernel_from_calendar (R : Finset V) (x : Finset V→Bool)
    (W i : ℕ) (hW : R.card≤W+2) (hi : i≤R.card) (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    let s := referenceActionState R (fun _=>True) x i
    let h := referenceGraphHistory (physicalReferenceCountStep R W) i x
    physicalReferenceCountKernel R W q hq hq1 s=
      referenceIntegerKernel q hq hq1 (literalReferenceRemaining R.card) h := by
  let s := referenceActionState R (fun _=>True) x i
  let h := referenceGraphHistory (physicalReferenceCountStep R W) i x
  have he := ordinary_reference_count_state_aligned R x W i hW hi
  have hRm : (R\s.found).card=R.card-(ordinalFromCounts h).known := by
    rw [card_sdiff (referenceActionState_clean R (fun _=>True) x i).found,←he.2]
  have hE : s.queue=[]↔(ordinalFromCounts h).queue=[] := by
    rw [←List.length_eq_zero_iff,←List.length_eq_zero_iff,he.1]
  change physicalReferenceCountKernel R W q hq hq1 s=
    referenceIntegerKernel q hq hq1 (literalReferenceRemaining R.card) h
  cases hqS : s.queue with
  | nil => simp [physicalReferenceCountKernel,hqS,referenceIntegerKernel,literalReferenceRemaining,hE.mp hqS]
  | cons v L =>
    have hne : (ordinalFromCounts h).queue≠[] := fun hz=>List.cons_ne_nil _ _ (hqS.symm.trans (hE.mpr hz))
    simp [physicalReferenceCountKernel,hqS,referenceIntegerKernel,literalReferenceRemaining,hne,hRm]

#print axioms ordinary_reference_count_kernel_from_calendar
end
end JSP960.CriticalQuery.FixedSample


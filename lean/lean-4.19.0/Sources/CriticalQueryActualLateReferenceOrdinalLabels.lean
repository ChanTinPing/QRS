module

public import CriticalQueryActualLateReferenceCountPath
public import CriticalQueryActualLateReferenceMacroUnread
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [DecidableEq V]

def refMacroBirth (R : Finset V) (x : Finset V→Bool) (i : ℕ) : List V :=
  let s := referenceActionState R (fun _=>True) x i
  let t := referenceActionState R (fun _=>True) x (i+1)
  t.queue.drop s.queue.tail.length

def refMacroDiscovered (R : Finset V) (x : Finset V→Bool) : ℕ→List V
  | 0=>[]
  | i+1=>refMacroDiscovered R x i++refMacroBirth R x i

theorem ref_macro_row_decomposition (R : Finset V) (x : Finset V→Bool) (i : ℕ)
    (hi : i<R.card) :
    let s := referenceActionState R (fun _=>True) x i
    let t := referenceActionState R (fun _=>True) x (i+1)
    let b := refMacroBirth R x i
    t.queue=s.queue.tail++b ∧ t.found=s.found∪b.toFinset ∧ b.Nodup ∧
      Disjoint s.found b.toFinset ∧
      t.processed.card=s.processed.card+(if s.queue=[] then 0 else 1) := by
  let g : RefFIFOState V→Prop := fun _=>True
  let s := referenceActionState R g x i
  let t := referenceActionState R g x (i+1)
  let b := refMacroBirth R x i
  have hc := referenceActionState_clean R g x i
  have ht := referenceActionState_clean R g x (i+1)
  have hP : s.processed.card<R.card := (ordinary_reference_processed_le_actions R x i).trans_lt hi
  have hRun : g s ∧ s.processed.card<R.card := ⟨True.intro,hP⟩
  change t.queue=s.queue.tail++b ∧ t.found=s.found∪b.toFinset ∧ b.Nodup ∧
      Disjoint s.found b.toFinset ∧
      t.processed.card=s.processed.card+(if s.queue=[] then 0 else 1)
  cases hQ : s.queue with
  | nil =>
    have hB : b=t.queue := by change t.queue.drop s.queue.tail.length=_; simp [hQ]
    have hNext : t=(referenceFIFO R R.toList (R.card+1)).run x (referencePreRowTime s) s := by
      rw [show t=(referenceFullFIFO R).run x (referenceActionAdvance R g s) s from referenceActionState_next R g x i]
      simp [referenceActionAdvance,referencePreRowTime,hRun,hQ,referenceFullFIFO]
    have hProc := (refFIFO_prep_queue R x s hc hP).2.1
    rw [←hNext] at hProc
    have hS : s.found=s.processed := by
      have hh := hc.all
      change s.found=s.processed∪s.queue.toFinset at hh
      simpa only [hQ,List.toFinset_nil,union_empty] using hh
    refine ⟨by simp [hB],?_,?_,?_,?_⟩
    · rw [hB,hS,←hProc]
      exact ht.all
    · rw [hB]; exact ht.nodup
    · rw [hB,hS,←hProc]; exact ht.disjoint
    · simp [hProc]
  | cons v L =>
    let ℓ := referenceRowBirthList x v s.found (R.erase v).toList
    have hNext : t=(referenceFIFO R R.toList (R.card+1)).run x (R.card+1) s := by
      rw [show t=(referenceFullFIFO R).run x (referenceActionAdvance R g s) s from referenceActionState_next R g x i]
      simp [referenceActionAdvance,hRun,hQ,referenceFullFIFO]
    have hB := (refFIFO_batch_finish_clean R x s hc v L hQ)
    change _ ∧ ((referenceFIFO R R.toList (R.card+1)).run x (R.card+1) s).processed.card=s.processed.card+1 ∧
      ((referenceFIFO R R.toList (R.card+1)).run x (R.card+1) s).queue=L++ℓ ∧
      ℓ.toFinset=(R\s.found).filter (fun u=>x {v,u}=true) ∧ ℓ.Nodup at hB
    rw [←hNext] at hB
    have hSat : b=ℓ := by
      change t.queue.drop s.queue.tail.length=_
      rw [hB.2.2.1,hQ,List.tail_cons,List.drop_left]
    rw [hSat]
    have hDS : Disjoint s.found ℓ.toFinset := by
      rw [hB.2.2.2.1]
      exact disjoint_left.mpr (fun z hz h=> (mem_sdiff.mp (mem_filter.mp h).1).2 hz)
    have hDif := (referenceAction_pop_exact_birth_set R g x i hRun v L hQ).1
    change t.found\s.found=(R\s.found).filter (fun u=>x {v,u}=true) at hDif
    have hMo : s.found⊆t.found := by
      dsimp [s,t,referenceActionState]
      rw [referenceActionTime,reference_run_add]
      exact (referenceFullFIFO R).discovered_mono x _ _
    have hD : t.found=s.found∪ℓ.toFinset := by
      rw [hB.2.2.2.1,←hDif]
      ext z
      simp only [mem_union,mem_sdiff]
      by_cases hz : z∈s.found
      · simp [hz,hMo hz]
      · simp [hz]
    exact ⟨by simpa only [hQ,List.tail_cons] using hB.2.2.1,hD,hB.2.2.2.2,hDS,
      by simpa only [hQ,List.cons_ne_nil,ite_false] using hB.2.1⟩

theorem ref_macro_discovered_aligned (R : Finset V) (x : Finset V→Bool) (i : ℕ) (hi : i≤R.card) :
    let s := referenceActionState R (fun _=>True) x i
    let b := refMacroDiscovered R x i
    b.Nodup ∧ b.toFinset=s.found ∧ s.queue=b.drop s.processed.card := by
  let g : RefFIFOState V→Prop := fun _=>True
  induction i with
  | zero => exact ⟨by simp [refMacroDiscovered],rfl,rfl⟩
  | succ i ih =>
    let s := referenceActionState R g x i
    let t := referenceActionState R g x (i+1)
    let a := refMacroDiscovered R x i
    let b := refMacroBirth R x i
    have hI : a.Nodup ∧ a.toFinset=s.found ∧ s.queue=a.drop s.processed.card := ih (i.le_succ.trans hi)
    have hStep := ref_macro_row_decomposition R x i (Nat.lt_of_succ_le hi)
    change t.queue=s.queue.tail++b ∧ t.found=s.found∪b.toFinset ∧ b.Nodup ∧
      Disjoint s.found b.toFinset ∧ t.processed.card=s.processed.card+(if s.queue=[] then 0 else 1) at hStep
    have hL : a.length=s.found.card := by rw [←hI.2.1,List.toFinset_card_of_nodup hI.1]
    have hC := (referenceActionState_clean R g x i).card_known
    change s.found.card=s.processed.card+s.queue.length at hC
    change (a++b).Nodup ∧ (a++b).toFinset=t.found ∧ t.queue=(a++b).drop t.processed.card
    refine ⟨?_,by rw [List.toFinset_append,hI.2.1,hStep.2.1],?_⟩
    · apply List.nodup_append.mpr
      refine ⟨hI.1,hStep.2.2.1,?_⟩
      intro u hu v hv huv
      subst v
      exact disjoint_left.mp hStep.2.2.2.1
        (by rw [←hI.2.1,List.mem_toFinset]; exact hu) (List.mem_toFinset.mpr hv)
    · have hLe : t.processed.card≤a.length := by
        rw [hL,hC,hStep.2.2.2.2]
        cases s.queue <;> simp
      have hTail : s.queue.tail=a.drop t.processed.card := by
        rw [hStep.2.2.2.2]
        cases hs : s.queue with
        | nil => simpa [hs] using hI.2.2
        | cons v L =>
          simp only [List.cons_ne_nil,ite_false]
          rw [←List.drop_drop,←hI.2.2,hs]
          rfl
      rw [List.drop_append_of_le_length hLe,hStep.1,hTail]

#print axioms ref_macro_discovered_aligned
end
end JSP960.CriticalQuery.FixedSample


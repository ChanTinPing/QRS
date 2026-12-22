module

public import CriticalQueryReferenceActionKernel
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [Fintype V] in
theorem referenceActionSupplement_mono (R : Finset V) (g : RefFIFOState V→Prop) (x : Finset V→Bool) :
    Monotone (referenceActionSupplement R g x) :=
  monotone_nat_of_le_succ (fun i => by rw [referenceActionSupplement]; exact subset_union_left)

omit [Fintype V] in
theorem referenceActionAugmentedTape_refines (R : Finset V) (g : RefFIFOState V→Prop) (a b : ℕ) (hab : a≤b)
    (x y : Finset V→Bool) (h : referenceActionAugmentedTape R g b y=referenceActionAugmentedTape R g b x) :
    referenceActionAugmentedTape R g a y=referenceActionAugmentedTape R g a x := by
  have hf := (referenceActionAugmentedTape_fiber R g b x y).mp h
  apply (referenceActionAugmentedTape_fiber R g a x y).mpr
  refine ⟨reference_fifo_tape_truncate_eq R y x _ _ (referenceActionTime_mono R g x hab) hf.1,?_⟩
  intro e he
  exact hf.2 e (referenceActionSupplement_mono R g x hab he)

omit [Fintype V] in
theorem referenceAction_pop_exact_birth_set (R : Finset V) (g : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ)
    (hRun : g (referenceActionState R g x i) ∧ (referenceActionState R g x i).processed.card<R.card)
    (v : V) (L : List V) (hQ : (referenceActionState R g x i).queue=v::L) :
    let s := referenceActionState R g x i
    let t := referenceActionState R g x (i+1)
    let B := (R\s.found).filter (fun u=>x {v,u}=true)
    t.found\s.found=B ∧ v∈t.processed := by
  dsimp only
  let s := referenceActionState R g x i
  let t := referenceActionState R g x (i+1)
  have hC := referenceActionState_clean R g x i
  have hvD : v∈s.found := by change v∈(referenceActionState R g x i).found; rw [hC.all,hQ]; simp
  have hvR := hC.found hvD
  have ht : 1+(R.erase v).toList.length+1=R.card+1 := by
    rw [length_toList,card_erase_of_mem hvR]
    have hp : 0<R.card := card_pos.mpr ⟨v,hvR⟩
    omega
  have hNext : t=(referenceFullFIFO R).run x (R.card+1) s := by
    change referenceActionState R g x (i+1)=_
    rw [referenceActionState_next]
    change (referenceFullFIFO R).run x (referenceActionAdvance R g s) s=_
    change s.queue=v::L at hQ
    change g s ∧ s.processed.card<R.card at hRun
    simp [referenceActionAdvance,hRun,hQ]
  have hS : s=⟨s.found,v::L,none,s.processed⟩ := by
    have hScan := hC.scan
    change s.scan=none at hScan
    change s.queue=v::L at hQ
    rw [←hQ,←hScan]
  have hB := reference_row_finish_from_queue R R.toList (R.card+1) (by omega) x
    s.found s.processed L v hC.found hvD
  dsimp only at hB
  rw [ht,←hS] at hB
  change (referenceFullFIFO R).run x (R.card+1) s=_ at hB
  rw [←hNext] at hB
  change t.found\s.found=_ ∧ v∈t.processed
  constructor
  · rw [congrArg RefFIFOState.found hB]
    rw [reference_row_ordinary_candidate R s.found x v hvD]
    ext u
    simp only [mem_sdiff,mem_union,mem_filter]
    tauto
  · rw [congrArg RefFIFOState.processed hB]
    exact mem_insert_self ..

omit [Fintype V] [Fintype J] in
theorem referenceActionOut_observed_next
    (R : Finset V) (g : RefFIFOState V→Prop) (W i : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (x y : Finset V→Bool)
    (h : referenceActionAugmentedTape R g (i+1) y=referenceActionAugmentedTape R g (i+1) x) :
    referenceActionOut R g W bin i y=referenceActionOut R g W bin i x := by
  classical
  have hT := referenceActionAugmentedTape_refines R g i (i+1) (Nat.le_succ i) x y h
  have hS := referenceActionState_known R g i y x (congrArg Prod.fst hT)
  let s := referenceActionState R g x i
  change referenceActionState R g y i=s at hS
  unfold referenceActionOut
  rw [hS]
  change referenceActionKnownOut R g W bin s y=referenceActionKnownOut R g W bin s x
  by_cases hRun : g s ∧ s.processed.card<R.card
  · cases hQ : s.queue with
    | nil => simp [referenceActionKnownOut,hRun,hQ]
    | cons v L =>
      let A := R\s.found
      let D := s.queue.tail.toFinset
      let I := Fintype.equivFinOfCardEq (Fintype.card_coe A)
      let r (w : Finset V→Bool) (k : Fin A.card) (z : Option ↥D) :=
        w {(I.symm k).val,referenceMarkEndpoint v D z}
      have hEq (a : ↥A) : x {v,a.val}=y {v,a.val} := by
        have hst := referenceAction_pop_exact_birth_set R g x i hRun v L hQ
        have hagr := referenceFIFO_run_agreement R R.toList (R.card+1) (referenceActionTime R g x (i+1))
          x y refFIFOStart refFIFO_start_inventory (refFIFO_start_agreement R x y)
          ((referenceActionAugmentedTape_fiber R g (i+1) x y).mp h).1.symm
        have hD := referenceActionState_clean R g x i
        have hP : v∈s.found := by rw [hD.all,hQ]; simp
        have hne : a.val≠v := fun he => (mem_sdiff.mp a.prop).2 (he.symm ▸ hP)
        exact hagr.1 v hst.2 a.val (mem_sdiff.mp a.prop).1 hne
      have hMark (k : Fin A.card) :
          referenceMarkOutcome (bin s) (r y k)=referenceMarkOutcome (bin s) (r x k) := by
        let a := I.symm k
        have hParent : r x k none=r y k none := by
          change x {a.val,v}=y {a.val,v}
          rw [pair_comm]
          exact hEq a
        by_cases hp : r x k none=true
        · have hSt := referenceAction_pop_exact_birth_set R g x i hRun v L hQ
          have hv : a.val∈(referenceActionState R g x (i+1)).found\s.found := by
            rw [hSt.1]
            refine mem_filter.mpr ⟨a.prop,?_⟩
            change x {a.val,v}=true at hp
            simpa only [pair_comm] using hp
          have hFull : r y k=r x k := by
            funext z
            cases z with
            | none => exact hParent.symm
            | some u =>
              have he : ({a.val,u.val}:Finset V)∈referenceActionSupplement R g x (i+1) := by
                refine mem_union_right _ (mem_image.mpr ?_)
                exact ⟨(a.val,u.val),mem_product.mpr ⟨hv,u.prop⟩,rfl⟩
              exact ((referenceActionAugmentedTape_fiber R g (i+1) x y).mp h).2 _ he
          rw [hFull]
        · have hy : r y k none≠true := hParent ▸ hp
          rw [(referenceMarkOutcome_none _ _).mpr hy,(referenceMarkOutcome_none _ _).mpr hp]
      have hOutEq : referenceVisibleReport (bin s) W A.card (r y)=
          referenceVisibleReport (bin s) W A.card (r x) := by
        unfold referenceVisibleReport
        have hE : (fun k=>referenceOneSite W (referenceMarkOutcome (bin s) (r y k))) =
            (fun k=>referenceOneSite W (referenceMarkOutcome (bin s) (r x k))) := by
          funext k
          rw [hMark k]
        rw [hE]
      simp only [referenceActionKnownOut,hRun,true_and,ite_true,hQ,List.head?_cons]
      exact congrArg some hOutEq
  · simp [referenceActionKnownOut,hRun]

omit [Fintype V] [Fintype J] in
theorem referenceActionReportHistory_observed
    (R : Finset V) (g : RefFIFOState V→Prop) (W i : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (x y : Finset V→Bool)
    (h : referenceActionAugmentedTape R g i y=referenceActionAugmentedTape R g i x) :
    referenceGraphHistory (referenceActionOut R g W bin) i y=
      referenceGraphHistory (referenceActionOut R g W bin) i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hT := referenceActionAugmentedTape_refines R g i (i+1) (Nat.le_succ i) x y h
    rw [referenceGraphHistory,referenceGraphHistory,ih hT,referenceActionOut_observed_next R g W i bin x y h]

end
end JSP960.CriticalQuery.Reference

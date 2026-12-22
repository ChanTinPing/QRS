module

public import CriticalQueryReferenceActionKernel
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [Fintype V] in
theorem RefFIFOBatchClean.card_known {R : Finset V} {s : RefFIFOState V} (h : RefFIFOBatchClean R s) :
    s.found.card=s.processed.card+s.queue.length := by
  rw [h.all,card_union_of_disjoint h.disjoint,List.toFinset_card_of_nodup h.nodup]

def referenceActionCoordinates (s : RefFIFOState V) : ℕ×ℕ :=
  (s.queue.length,s.found.card)

omit [Fintype V] in
theorem referenceAction_root_coordinates (R : Finset V) (g : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ)
    (hRun : g (referenceActionState R g x i) ∧ (referenceActionState R g x i).processed.card<R.card)
    (hQ : (referenceActionState R g x i).queue=[]) :
    referenceActionCoordinates (referenceActionState R g x (i+1))=
      (1,(referenceActionState R g x i).found.card+1) := by
  let s := referenceActionState R g x i
  let t := referenceActionState R g x (i+1)
  have hC := referenceActionState_clean R g x i
  have hF := refFIFO_prep_queue R x s hC hRun.2
  have hNext : t=(referenceFullFIFO R).run x (referencePreRowTime s) s := by
    change referenceActionState R g x (i+1)=_
    rw [referenceActionState_next]
    change (referenceFullFIFO R).run x (referenceActionAdvance R g s) s=_
    change s.queue=[] at hQ
    change g s ∧ s.processed.card<R.card at hRun
    simp [referenceActionAdvance,referencePreRowTime,hRun,hQ]
  change RefFIFOBatchClean R ((referenceFullFIFO R).run x (referencePreRowTime s) s) ∧
    ((referenceFullFIFO R).run x (referencePreRowTime s) s).processed=s.processed ∧
    (((referenceFullFIFO R).run x (referencePreRowTime s) s).queue.length:ℝ)=
      (s.queue.length:ℝ)+(if s.queue=[] then 1 else 0) ∧ _ at hF
  rw [←hNext] at hF
  have hQl : t.queue.length=1 := by
    have H := hF.2.2.1
    change s.queue=[] at hQ
    simp only [hQ,List.length_nil,Nat.cast_zero,ite_true,zero_add] at H
    exact_mod_cast H
  have hS : s.found.card=s.processed.card := by
    have H := hC.card_known
    change s.found.card=s.processed.card+s.queue.length at H
    rw [hQ] at H
    simpa using H
  change (t.queue.length,t.found.card)=_
  rw [hF.1.card_known,hF.2.1,hQl,hS]

omit [Fintype V] in
theorem referenceAction_pop_coordinates (R : Finset V) (g : RefFIFOState V→Prop)
    (x : Finset V→Bool) (i : ℕ)
    (hRun : g (referenceActionState R g x i) ∧ (referenceActionState R g x i).processed.card<R.card)
    (v : V) (L : List V) (hQ : (referenceActionState R g x i).queue=v::L) :
    let s := referenceActionState R g x i
    let B := ((R\s.found).filter (fun u=> x {v,u}=true)).card
    referenceActionCoordinates (referenceActionState R g x (i+1))=
      (s.queue.length-1+B,s.found.card+B) := by
  dsimp only
  let s := referenceActionState R g x i
  let t := referenceActionState R g x (i+1)
  let B := ((R\s.found).filter (fun u=> x {v,u}=true)).card
  have hC := referenceActionState_clean R g x i
  have hF := refFIFO_batch_finish_clean R x s hC v L hQ
  have hNext : t=(referenceFullFIFO R).run x (R.card+1) s := by
    change referenceActionState R g x (i+1)=_
    rw [referenceActionState_next]
    change (referenceFullFIFO R).run x (referenceActionAdvance R g s) s=_
    change s.queue=v::L at hQ
    change g s ∧ s.processed.card<R.card at hRun
    simp [referenceActionAdvance,hRun,hQ]
  let b := referenceRowBirthList x v s.found (R.erase v).toList
  change RefFIFOBatchClean R ((referenceFullFIFO R).run x (R.card+1) s) ∧
    ((referenceFullFIFO R).run x (R.card+1) s).processed.card=s.processed.card+1 ∧
    ((referenceFullFIFO R).run x (R.card+1) s).queue=L++b ∧ _ at hF
  rw [←hNext] at hF
  have hbl : b.length=B := by rw [←List.toFinset_card_of_nodup hF.2.2.2.2,hF.2.2.2.1]
  have hs : s.found.card=s.processed.card+s.queue.length := hC.card_known
  change (t.queue.length,t.found.card)=(s.queue.length-1+B,s.found.card+B)
  rw [hF.1.card_known,hF.2.1,hF.2.2.1,hs]
  change s.queue=v::L at hQ
  rw [hQ,List.length_append,List.length_cons,hbl]
  congr 1; omega

omit [Fintype V] in
theorem referenceActionOut_exact_birth_count
    (R : Finset V) (g : RefFIFOState V→Prop) (W : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (x : Finset V→Bool) (i : ℕ)
    (hRun : g (referenceActionState R g x i) ∧ (referenceActionState R g x i).processed.card<R.card)
    (v : V) (L : List V) (hQ : (referenceActionState R g x i).queue=v::L)
    (hClip : ((R\(referenceActionState R g x i).found).filter (fun u=>x {v,u}=true)).card≤W+2) :
    ∃ a : FIFOColorReport J W, referenceActionOut R g W bin i x=some a ∧
      visibleBirthCount a=((R\(referenceActionState R g x i).found).filter (fun u=>x {v,u}=true)).card := by
  classical
  let s := referenceActionState R g x i
  let A := R\s.found
  let I := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let row (k : Fin A.card) (z : Option ↥(s.queue.tail.toFinset)) :=
    x {(I.symm k).val,referenceMarkEndpoint v s.queue.tail.toFinset z}
  have he : (∑ k, if row k none then (1:ℕ) else 0)=
      (A.filter (fun u=>x {v,u}=true)).card := by
    have hC : (∑ k, if row k none then (1:ℕ) else 0)=
      ∑ k : ↥A,if x {k.val,v} then (1:ℕ) else 0 := by
      exact Fintype.sum_equiv I.symm _ _ (fun _ => rfl)
    rw [hC,sum_coe_sort A (fun u => if x {u,v} then (1:ℕ) else 0),←sum_filter]
    have hEq : A.filter (fun u=>x {u,v}=true)=A.filter (fun u=>x {v,u}=true) := by
      ext u
      simp only [mem_filter,show ({u,v}:Finset V)={v,u} by rw [pair_comm]]
    rw [hEq]
    simp
  refine ⟨referenceVisibleReport (bin s) W A.card row,?_,?_⟩
  · change referenceActionKnownOut R g W bin s x=_
    change s.queue=v::L at hQ
    change g s ∧ s.processed.card<R.card at hRun
    simp [referenceActionKnownOut,hRun,hQ,A,I,row]
  · rw [referenceVisibleReport_birth_count _ _ _ _ (he ▸ hClip),he]

end
end JSP960.CriticalQuery.Reference

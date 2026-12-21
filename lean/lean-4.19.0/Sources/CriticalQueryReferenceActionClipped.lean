module

public import CriticalQueryReferenceVisibleLatch
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [Fintype V] in
theorem referenceActionOut_clipped_birth_count
    (R : Finset V) (g : RefFIFOState V→Prop) (W : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (x : Finset V→Bool) (i : ℕ)
    (hRun : g (referenceActionState R g x i) ∧ (referenceActionState R g x i).processed.card<R.card)
    (v : V) (L : List V) (hQ : (referenceActionState R g x i).queue=v::L)
    :
    ∃ a : FIFOColorReport J W, referenceActionOut R g W bin i x=some a ∧
      min (W+2) ((R\(referenceActionState R g x i).found).filter (fun u=>x {v,u}=true)).card ≤ visibleBirthCount a := by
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
  · rw [←he]
    exact referenceVisibleReport_birth_count_clipped_floor _ _ _ _

end
end JSP960.CriticalQuery.Reference

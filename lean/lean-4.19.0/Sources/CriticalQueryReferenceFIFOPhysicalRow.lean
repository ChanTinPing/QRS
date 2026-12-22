module

public import CriticalQueryReferenceRefiningMGF
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def referenceRowBirthList (x : Finset V→Bool) (v : V) (D : Finset V) (L : List V) : List V :=
  L.filter (fun u => x {v,u} && decide (u∉D))

set_option maxHeartbeats 2200000 in
theorem reference_fifo_fullscan_exact (R : Finset V) (roots : List V) (cap : ℕ)
    (hCap : R.card<cap) (x : Finset V→Bool) (D Z : Finset V) (Q : List V) (v : V) (L : List V)
    (hD : D⊆R) (hv : v∈D) (hL : ∀ u∈L,u∈R) (hN : L.Nodup) :
    let F := referenceFIFO R roots cap
    let b := referenceRowBirthList x v D L
    F.run x L.length ⟨D,Q,some (v,L),Z⟩ = ⟨D∪b.toFinset,Q++b,some (v,[]),Z⟩ := by
  induction L generalizing D Q with
  | nil => simp [referenceRowBirthList,AnchoredExposure.run]
  | cons u L ih =>
    have hc : ¬D.card≥cap := not_le.mpr ((card_le_card hD).trans_lt hCap)
    have hu : u∈R := hL u (by simp)
    have ht : ∀ j∈L,j∈R := fun j hj => hL j (List.mem_cons_of_mem _ hj)
    have hun : u∉L := (List.nodup_cons.mp hN).1
    have hNd : L.Nodup := (List.nodup_cons.mp hN).2
    dsimp only [List.length_cons,AnchoredExposure.run]
    by_cases hb : x {v,u}=true ∧ u∉D
    · have hIns : insert u D⊆R := insert_subset hu hD
      have hStep :
          (referenceFIFO R roots cap).next x ⟨D,Q,some (v,u::L),Z⟩ =
          ⟨insert u D,Q++[u],some (v,L),Z⟩ := by
        simp [AnchoredExposure.next,referenceFIFO,refFIFOQuery,refFIFOUpdate,hc,hv,hb.1,hb.2]
      rw [hStep,ih _ _ hIns (mem_insert_of_mem hv) ht hNd]
      have hTail : referenceRowBirthList x v (insert u D) L=referenceRowBirthList x v D L := by
        unfold referenceRowBirthList
        apply List.filter_congr
        intro j hj
        have hne : j≠u := fun h => hun (h ▸ hj)
        simp [mem_insert,hne]
      have hbHead : referenceRowBirthList x v D (u::L)=u::referenceRowBirthList x v D L := by
        simp [referenceRowBirthList,hb.1,hb.2]
      rw [hTail,hbHead,List.toFinset_cons,List.append_assoc]
      congr 1
      ext j
      simp only [mem_union,mem_insert]
      tauto
    · have hStep :
          (referenceFIFO R roots cap).next x ⟨D,Q,some (v,u::L),Z⟩ =
          ⟨D,Q,some (v,L),Z⟩ := by
        simp only [AnchoredExposure.next,referenceFIFO,refFIFOQuery,refFIFOUpdate,hc,ite_false,hv,
          ite_true,Option.elim,true_and]
        simp [hb]
      rw [hStep,ih _ _ hD hv ht hNd]
      have hbHead : referenceRowBirthList x v D (u::L)=referenceRowBirthList x v D L := by
        simp [referenceRowBirthList,List.filter_cons]
        intro hxe
        by_contra hUE
        exact (hb ⟨hxe,hUE⟩).elim
      rw [hbHead]

end
end JSP960.CriticalQuery.Reference

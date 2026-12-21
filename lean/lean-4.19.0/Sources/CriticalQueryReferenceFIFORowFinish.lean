module

public import CriticalQueryReferenceFIFOPhysicalRow
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem reference_run_add (F : AnchoredExposure V (Finset V) (RefFIFOState V))
    (x : Finset V→Bool) (a b : ℕ) (s : RefFIFOState V) :
    F.run x (a+b) s=F.run x b (F.run x a s) := by
  induction a generalizing s with
  | zero => simp [AnchoredExposure.run]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (F.next x s)

theorem reference_row_birth_toFinset (x : Finset V→Bool) (v : V) (D : Finset V) (L : List V) :
    (referenceRowBirthList x v D L).toFinset =
      (L.toFinset\D).filter (fun u => x {v,u}=true) := by
  ext u
  simp [referenceRowBirthList,and_assoc,and_left_comm]; tauto

theorem reference_row_ordinary_candidate (R D : Finset V) (x : Finset V→Bool) (v : V)
    (hv : v∈D) :
    (referenceRowBirthList x v D (R.erase v).toList).toFinset =
      (R\D).filter (fun u => x {v,u}=true) := by
  rw [reference_row_birth_toFinset,toList_toFinset]
  ext u
  simp only [mem_filter,mem_sdiff,mem_erase]
  exact ⟨fun h => ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩,fun h => ⟨⟨⟨fun he => h.1.2 (he.symm ▸ hv),h.1.1⟩,h.1.2⟩,h.2⟩⟩

theorem reference_row_finish_from_queue (R : Finset V) (roots : List V) (cap : ℕ)
    (hCap : R.card<cap) (x : Finset V→Bool) (D Z : Finset V) (Q : List V) (v : V)
    (hD : D⊆R) (hv : v∈D) :
    let F := referenceFIFO R roots cap
    let L := (R.erase v).toList
    let b := referenceRowBirthList x v D L
    F.run x (1+L.length+1) ⟨D,v::Q,none,Z⟩ = ⟨D∪b.toFinset,Q++b,none,insert v Z⟩ := by
  dsimp only
  let F := referenceFIFO R roots cap
  let L := (R.erase v).toList
  let b := referenceRowBirthList x v D L
  have hc : ¬D.card≥cap := not_le.mpr ((card_le_card hD).trans_lt hCap)
  have hStart : F.next x ⟨D,v::Q,none,Z⟩=⟨D,Q,some (v,L),Z⟩ := by
    simp [F,L,AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hc]
  have hRow := reference_fifo_fullscan_exact R roots cap hCap x D Z Q v L hD hv
    (fun j hj => (mem_erase.mp (mem_toList.mp hj)).2) (R.erase v).nodup_toList
  have hDB : D∪b.toFinset⊆R := by
    apply union_subset hD
    rw [show b.toFinset=(R\D).filter (fun u => x {v,u}=true) from reference_row_ordinary_candidate R D x v hv]
    exact (filter_subset _ _).trans sdiff_subset
  have hBC : ¬(D∪b.toFinset).card≥cap := not_le.mpr ((card_le_card hDB).trans_lt hCap)
  have hEnd : F.next x ⟨D∪b.toFinset,Q++b,some (v,[]),Z⟩=
      ⟨D∪b.toFinset,Q++b,none,insert v Z⟩ := by
    simp [F,AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hBC]
  change F.run x (1+L.length+1) _=_
  rw [reference_run_add _ _ _ 1,reference_run_add _ _ 1 L.length]
  change F.next x (F.run x L.length (F.next x ⟨D,v::Q,none,Z⟩))=_
  rw [hStart]
  change F.run x L.length ⟨D,Q,some (v,L),Z⟩=⟨D∪b.toFinset,Q++b,some (v,[]),Z⟩ at hRow
  rw [hRow,hEnd]

end
end JSP960.CriticalQuery.Reference

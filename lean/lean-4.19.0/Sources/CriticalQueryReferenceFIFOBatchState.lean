module

public import CriticalQueryReferenceFIFORowFinish
public import CriticalQueryReferenceFIFOConditionalMGF
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

structure RefFIFOBatchClean (R : Finset V) (s : RefFIFOState V) : Prop where
  scan : s.scan=none
  found : s.found⊆R
  all : s.found=s.processed∪s.queue.toFinset
  nodup : s.queue.Nodup
  disjoint : Disjoint s.processed s.queue.toFinset

theorem RefFIFOBatchClean.procSub {R : Finset V} {s : RefFIFOState V}
    (h : RefFIFOBatchClean R s) : s.processed⊆s.found := by rw [h.all]; exact subset_union_left

theorem refFIFO_batch_clean_zero (R : Finset V) :
    RefFIFOBatchClean R (refFIFOStart : RefFIFOState V) :=
  ⟨rfl,empty_subset _,by simp [refFIFOStart],List.nodup_nil,by simp [refFIFOStart]⟩

def referencePreRowTime (s : RefFIFOState V) : ℕ := if s.queue=[] then 1 else 0

theorem refFIFO_prep_queue (R : Finset V) (x : Finset V→Bool)
    (S : RefFIFOState V) (h : RefFIFOBatchClean R S) (hi : S.processed.card<R.card) :
    let F := referenceFIFO R R.toList (R.card+1)
    let t := F.run x (referencePreRowTime S) S
    RefFIFOBatchClean R t ∧ t.processed=S.processed ∧
      (t.queue.length:ℝ)=(S.queue.length:ℝ)+(if S.queue=[] then 1 else 0) ∧
      ∃ v L,t.queue=v::L := by
  cases hQ : S.queue with
  | nil =>
    have hD : S.found=S.processed := by simpa [hQ] using h.all
    have hExists : ∃ v∈R.toList, decide (v∈R∧v∉S.found)=true := by
      have hcard : S.found.card<R.card := hD ▸ hi
      have hU : ¬R⊆S.found := fun hs => (not_le.mpr hcard) (card_le_card hs)
      obtain ⟨v,hv,hn⟩ := not_subset.mp hU
      exact ⟨v,mem_toList.mpr hv,decide_eq_true ⟨hv,hn⟩⟩
    cases hR : R.toList.find? (fun v => decide (v∈R∧v∉S.found)) with
    | none =>
      obtain ⟨v,hv,hv'⟩ := hExists
      exact ((List.find?_eq_none.mp hR _ hv) hv').elim
    | some v =>
      have hV := of_decide_eq_true
        (List.find?_some (p := fun j : V => decide (j∈R∧j∉S.found)) hR)
      have hc : ¬S.found.card≥R.card+1 := by have := card_le_card h.found; omega
      have hf : (referenceFIFO R R.toList (R.card+1)).next x S =
          ⟨insert v S.found,[v],none,S.processed⟩ := by
        simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hc,ite_false,h.scan,hQ,hR]
      have hp : v∉S.processed := by simpa only [hD] using hV.2
      simp only [referencePreRowTime,hQ,ite_true,AnchoredExposure.run,hf]
      refine ⟨⟨rfl,insert_subset hV.1 h.found,?_,by simp,?_⟩,trivial,by simp,⟨v,[],rfl⟩⟩
      · ext w
        simp [hD]
      · simpa using hp
  | cons v L =>
    simp only [referencePreRowTime,hQ,List.cons_ne_nil,ite_false,AnchoredExposure.run,add_zero]
    exact ⟨h,trivial,trivial,⟨v,L,rfl⟩⟩

theorem refFIFO_batch_finish_clean (R : Finset V) (x : Finset V→Bool)
    (s : RefFIFOState V) (h : RefFIFOBatchClean R s) (v : V) (Q : List V) (hQ : s.queue=v::Q) :
    let F := referenceFIFO R R.toList (R.card+1)
    let t := F.run x (R.card+1) s
    let b := referenceRowBirthList x v s.found (R.erase v).toList
    RefFIFOBatchClean R t ∧ t.processed.card=s.processed.card+1 ∧
      t.queue=Q++b ∧
      b.toFinset=(R\s.found).filter (fun u => x {v,u}=true) ∧ b.Nodup := by
  have hD : v∈s.found := by rw [h.all,hQ]; simp
  have hV : v∈R := h.found hD
  have hNo : v∉s.processed := fun he =>
    disjoint_left.mp h.disjoint he (by simp [hQ])
  have hqn := List.nodup_cons.mp (show (v::Q).Nodup from hQ ▸ h.nodup)
  let b := referenceRowBirthList x v s.found (R.erase v).toList
  have hb : b.toFinset=(R\s.found).filter (fun u => x {v,u}=true) :=
    reference_row_ordinary_candidate R s.found x v hD
  have hBD : Disjoint b.toFinset s.found := by
    rw [hb]
    exact disjoint_left.mpr (fun u hu hd => (mem_sdiff.mp (mem_filter.mp hu).1).2 hd)
  have hBN : b.Nodup := (R.erase v).nodup_toList.filter _
  have hBC : b.toFinset⊆R := by rw [hb]; exact (filter_subset _ _).trans sdiff_subset
  have hf := reference_row_finish_from_queue R R.toList (R.card+1) (by omega) x
    s.found s.processed Q v h.found hD
  have hs : s=⟨s.found,v::Q,none,s.processed⟩ := by
    have hscan := h.scan
    cases s
    simp_all
  have ht : 1+(R.erase v).toList.length+1=R.card+1 := by
    rw [length_toList,card_erase_of_mem hV]
    have hh : 0<R.card := card_pos.mpr ⟨v,hV⟩
    omega
  dsimp only at hf
  rw [ht,←hs] at hf
  dsimp only
  rw [hf]
  refine ⟨⟨rfl,union_subset h.found hBC,?_,?_,?_⟩,card_insert_of_notMem hNo,rfl,hb,hBN⟩
  · ext u
    simp only [List.toFinset_append,mem_union,mem_insert]
    rw [h.all,hQ,List.toFinset_cons]
    simp only [mem_union,mem_insert]
    tauto
  · apply List.nodup_append.mpr ⟨hqn.2,hBN,?_⟩
    intro u hu w hB huw
    subst w
    exact disjoint_left.mp hBD (List.mem_toFinset.mpr hB) (by rw [h.all,hQ]; simp [hu])
  · rw [List.toFinset_append,disjoint_union_right]
    refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
    · intro u hu huQ
      rcases mem_insert.mp hu with rfl|hp
      · exact hqn.1 (List.mem_toFinset.mp huQ)
      · exact disjoint_left.mp h.disjoint hp (by rw [hQ]; simp [List.mem_toFinset.mp huQ])
    · intro u hu huB
      apply disjoint_left.mp hBD huB
      exact (mem_insert.mp hu).elim (fun he => he.symm ▸ hD) (h.procSub ·)

end
end JSP960.CriticalQuery.Reference

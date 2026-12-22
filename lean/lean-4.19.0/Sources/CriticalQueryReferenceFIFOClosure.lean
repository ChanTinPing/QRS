module

public import CriticalQueryReferenceFIFOInventory
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
variable {V : Type*} [DecidableEq V]

def RefFIFOEdgeInvariant (R : Finset V) (x : Finset V→Bool) (s : RefFIFOState V) : Prop :=
  (∀ v∈s.processed,∀ u∈R,u≠v→x {v,u}=true→u∈s.found) ∧
    ∀ v todo,s.scan=some (v,todo)→∀ u∈R,u≠v→u∉todo→x {v,u}=true→u∈s.found

theorem refFIFO_start_edges (R : Finset V) (x : Finset V→Bool) :
    RefFIFOEdgeInvariant R x (refFIFOStart : RefFIFOState V) := by
  simp [RefFIFOEdgeInvariant,refFIFOStart]

set_option maxHeartbeats 2500000 in
theorem referenceFIFO_next_edgeInvariant (R : Finset V) (roots : List V) (cap : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) (hInv : RefFIFOInventory s)
    (hE : RefFIFOEdgeInvariant R x s) :
    RefFIFOEdgeInvariant R x ((referenceFIFO R roots cap).next x s) := by
  obtain ⟨hClosed,hPartial⟩ := hE
  by_cases hCap : s.found.card≥cap
  · simpa [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,RefFIFOEdgeInvariant]
      using And.intro hClosed hPartial
  cases hS : s.scan with
  | none =>
    cases hQ : s.queue with
    | nil =>
      cases hR : roots.find? (fun v => decide (v∈R∧v∉s.found)) with
      | none =>
        simpa only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,ite_false,hS,hQ,hR,RefFIFOEdgeInvariant]
          using And.intro hClosed hPartial
      | some v =>
        simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,ite_false,hS,hQ,hR,RefFIFOEdgeInvariant]
        refine ⟨?_,by simp⟩
        intro a ha b hb hne hbit
        exact mem_insert_of_mem (hClosed a ha b hb hne hbit)
    | cons v L =>
      simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,ite_false,hS,hQ,RefFIFOEdgeInvariant]
      refine ⟨hClosed,?_⟩
      intro a todo hScan u hu hne hTodo _
      have he := Option.some.inj hScan
      have ha : a=v := (congrArg Prod.fst he).symm
      have hT : todo=(R.erase v).toList := (congrArg Prod.snd he).symm
      subst a
      subst todo
      exact (hTodo (mem_toList.mpr (mem_erase.mpr ⟨hne,hu⟩))).elim
  | some vL =>
    obtain ⟨v,L⟩ := vL
    cases L with
    | nil =>
      simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,ite_false,hS,RefFIFOEdgeInvariant]
      refine ⟨?_,by simp⟩
      intro a ha u hu hne hbit
      rcases mem_insert.mp ha with rfl|ha
      · exact hPartial _ [] hS u hu hne (by simp) hbit
      · exact hClosed a ha u hu hne hbit
    | cons j L =>
      have hv : v∈s.found := hInv.2.1 v _ hS
      simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,refFIFOQuery,hCap,ite_false,hS,
        hv,ite_true,Option.elim,true_and]
      split
      · refine ⟨?_,?_⟩
        · intro a ha u hu hne hbit
          exact mem_insert_of_mem (hClosed a ha u hu hne hbit)
        · intro a todo ht u hu hne hTodo hbit
          have he := Option.some.inj ht
          have ha : a=v := (congrArg Prod.fst he).symm
          have hT : todo=L := (congrArg Prod.snd he).symm
          subst a
          subst todo
          by_cases huj : u=j
          · subst u; exact mem_insert_self ..
          · exact mem_insert_of_mem (hPartial v (j::L) hS u hu hne
              (fun hm => (List.mem_cons.mp hm).elim huj hTodo) hbit)
      · rename_i hNo
        refine ⟨hClosed,?_⟩
        intro a todo ht u hu hne hTodo hbit
        have he := Option.some.inj ht
        have ha : a=v := (congrArg Prod.fst he).symm
        have hT : todo=L := (congrArg Prod.snd he).symm
        subst a
        subst todo
        by_cases huj : u=j
        · subst u
          by_cases hMis : j∈s.found
          · exact hMis
          · exact (hNo ⟨hbit,hMis⟩).elim
        · exact hPartial v (j::L) hS u hu hne (fun hm => (List.mem_cons.mp hm).elim huj hTodo) hbit

theorem referenceFIFO_run_edgeInvariant (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) (hInv : RefFIFOInventory s)
    (hE : RefFIFOEdgeInvariant R x s) :
    RefFIFOEdgeInvariant R x ((referenceFIFO R roots cap).run x n s) := by
  induction n generalizing s with
  | zero => exact hE
  | succ n ih =>
    exact ih _ (refFIFOUpdate_inventory R roots cap s _ hInv)
      (referenceFIFO_next_edgeInvariant R roots cap x s hInv hE)

theorem referenceFIFO_no_cross_after_empty_queue
    (R : Finset V) (roots : List V) (cap n : ℕ) (x : Finset V→Bool)
    (s : RefFIFOState V) (hInv : RefFIFOInventory s) (hE : RefFIFOEdgeInvariant R x s) :
    let t := (referenceFIFO R roots cap).run x n s
    t.queue=[] → t.scan=none →
    ∀ v∈t.found,∀ u∈R\t.found,x {v,u}=false := by
  dsimp only
  let t := (referenceFIFO R roots cap).run x n s
  have HI := referenceFIFO_run_inventory R roots cap n x s hInv
  have HE := referenceFIFO_run_edgeInvariant R roots cap n x s hInv hE
  intro hQ hS v hv u hu
  have hp := HI.2.2 v hv
  change v∈t.processed ∨ v∈t.queue ∨ ∃ vs,t.scan=some (v,vs) at hp
  have hp' : v∈t.processed := by
    rcases hp with h|h|⟨_,h⟩
    · exact h
    · rw [hQ] at h; simp at h
    · rw [hS] at h; simp at h
  have ⟨hUR,hUn⟩ := mem_sdiff.mp hu
  have hne : u≠v := fun h => hUn (h.symm ▸ hv)
  by_cases hbit : x {v,u}=true
  · exact (hUn (HE.1 v hp' u hUR hne hbit)).elim
  · simpa using hbit

end JSP960.CriticalQuery.Reference

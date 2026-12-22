module

public import CriticalQueryReferenceFIFOInventory
public import CriticalQueryReferenceReadTrace
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
variable {V : Type*} [DecidableEq V]

def RefFIFOAgreement (R : Finset V) (x y : Finset V→Bool) (s : RefFIFOState V) : Prop :=
  (∀ v∈s.processed,∀ u∈R,u≠v→x {v,u}=y {v,u}) ∧
    ∀ v todo,s.scan=some (v,todo)→∀ u∈R,u≠v→u∉todo→x {v,u}=y {v,u}

theorem refFIFO_start_agreement (R : Finset V) (x y : Finset V→Bool) :
    RefFIFOAgreement R x y (refFIFOStart : RefFIFOState V) := by
  simp [RefFIFOAgreement,refFIFOStart]

set_option maxHeartbeats 2500000 in
theorem referenceFIFO_next_agreement (R : Finset V) (roots : List V) (cap : ℕ)
    (x y : Finset V→Bool) (s : RefFIFOState V) (hInv : RefFIFOInventory s)
    (hE : RefFIFOAgreement R x y s)
    (hRead : ∀ e, refFIFOQuery cap s=some e → x e=y e) :
    RefFIFOAgreement R x y ((referenceFIFO R roots cap).next x s) := by
  obtain ⟨hClosed,hPartial⟩ := hE
  by_cases hCap : s.found.card≥cap
  · simpa [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,RefFIFOAgreement]
      using And.intro hClosed hPartial
  cases hS : s.scan with
  | none =>
    cases hQ : s.queue with
    | nil =>
      cases hR : roots.find? (fun v => decide (v∈R∧v∉s.found)) with
      | none =>
        simpa only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,ite_false,hS,hQ,hR,RefFIFOAgreement]
          using And.intro hClosed hPartial
      | some v =>
        simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,ite_false,hS,hQ,hR,RefFIFOAgreement]
        refine ⟨?_,by simp⟩
        intro a ha b hb hne
        exact hClosed a ha b hb hne
    | cons v L =>
      simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,ite_false,hS,hQ,RefFIFOAgreement]
      refine ⟨hClosed,?_⟩
      intro a todo hScan u hu hne hTodo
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
      simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,hCap,ite_false,hS,RefFIFOAgreement]
      refine ⟨?_,by simp⟩
      intro a ha u hu hne
      rcases mem_insert.mp ha with rfl|ha
      · exact hPartial _ [] hS u hu hne (by simp)
      · exact hClosed a ha u hu hne
    | cons j L =>
      have hv : v∈s.found := hInv.2.1 v _ hS
      simp only [AnchoredExposure.next,referenceFIFO,refFIFOUpdate,refFIFOQuery,hCap,ite_false,hS,
        hv,ite_true,Option.elim,true_and]
      have hXY : x {v,j}=y {v,j} := hRead _ (by simp [refFIFOQuery,hCap,hS,hv])
      split
      all_goals
        refine ⟨hClosed,?_⟩
        intro a todo ht u hu hne hTodo
        have he := Option.some.inj ht
        have ha : a=v := (congrArg Prod.fst he).symm
        have hT : todo=L := (congrArg Prod.snd he).symm
        subst a
        subst todo
        by_cases huj : u=j
        · subst u
          exact hXY
        · exact hPartial v (j::L) hS u hu hne (fun hm => (List.mem_cons.mp hm).elim huj hTodo)

theorem referenceFIFO_run_agreement (R : Finset V) (roots : List V) (cap n : ℕ)
    (x y : Finset V→Bool) (s : RefFIFOState V) (hInv : RefFIFOInventory s)
    (hE : RefFIFOAgreement R x y s)
    (hTrace : (referenceFIFO R roots cap).readTrace x n s =
      (referenceFIFO R roots cap).readTrace y n s) :
    RefFIFOAgreement R x y ((referenceFIFO R roots cap).run x n s) := by
  induction n generalizing s with
  | zero => exact hE
  | succ n ih =>
    let F := referenceFIFO R roots cap
    change F.readTrace x (n+1) s=F.readTrace y (n+1) s at hTrace
    have hRead : ∀ e,refFIFOQuery cap s=some e → x e=y e := by
      intro e he
      change F.query s=some e at he
      have h := F.trace_fiber_iff x y (n+1) s |>.mp hTrace.symm e (x e)
        (by simp [AnchoredExposure.readTrace,he])
      exact h.symm
    have hNext : F.next x s=F.next y s := by
      cases he : F.query s with
      | none => simp [AnchoredExposure.next,he]
      | some e => exact congrArg _ (show (F.query s).elim false x=(F.query s).elim false y by
          simpa only [he,Option.elim] using hRead e he)
    have hTail : F.readTrace x n (F.next x s)=F.readTrace y n (F.next x s) := by
      cases he : F.query s with
      | none => simpa only [AnchoredExposure.readTrace,he,Option.elim,←hNext] using hTrace
      | some e =>
        simp only [AnchoredExposure.readTrace,he,Option.elim,←hNext,List.cons.injEq] at hTrace
        exact hTrace.2
    exact ih _ (refFIFOUpdate_inventory R roots cap s _ hInv)
      (referenceFIFO_next_agreement R roots cap x y s hInv hE hRead) hTail

theorem referenceFIFO_found_edges_determined_by_empty_tape
    (R : Finset V) (roots : List V) (cap n : ℕ) (x y : Finset V→Bool)
    (hTrace : (referenceFIFO R roots cap).readTrace x n refFIFOStart =
      (referenceFIFO R roots cap).readTrace y n refFIFOStart) :
    let t := (referenceFIFO R roots cap).run x n refFIFOStart
    t.queue=[] → t.scan=none →
    ∀ v∈t.found,∀ u∈R,u≠v→ x {v,u}=y {v,u} := by
  dsimp only
  let t := (referenceFIFO R roots cap).run x n refFIFOStart
  have HI := referenceFIFO_run_inventory R roots cap n x refFIFOStart refFIFO_start_inventory
  have HE := referenceFIFO_run_agreement R roots cap n x y refFIFOStart
    refFIFO_start_inventory (refFIFO_start_agreement R x y) hTrace
  intro hQ hS v hv
  have hp := HI.2.2 v hv
  change v∈t.processed ∨ v∈t.queue ∨ ∃ vs,t.scan=some (v,vs) at hp
  have hp' : v∈t.processed := by
    rcases hp with h|h|⟨_,h⟩
    · exact h
    · rw [hQ] at h; simp at h
    · rw [hS] at h; simp at h
  exact HE.1 v hp'

end JSP960.CriticalQuery.Reference

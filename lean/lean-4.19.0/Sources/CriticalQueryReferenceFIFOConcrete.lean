module

public import CriticalQueryReferenceFirstHit
public import Mathlib.Data.Finset.Dedup
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset

variable {V : Type*} [DecidableEq V]

/-- Verbatim one-bit implementation of a reference FIFO: a processing
vertex inspects one other vertex at a time; discovered vertices are
enqueued, and a new root is chosen only when the queue is empty.
The external order is fixed across the coupled reference graphs. -/
structure RefFIFOState (V : Type*) where
  found : Finset V
  queue : List V
  scan : Option (V×List V)
  processed : Finset V

def refFIFOStart : RefFIFOState V := ⟨∅,[],none,∅⟩

def refFIFOQuery (cap : ℕ) (s : RefFIFOState V) : Option (Finset V) :=
  if s.found.card≥cap then none else
  match s.scan with
  | some (v,u::_) => if v∈s.found then some {v,u} else none
  | _ => none

noncomputable def refFIFOUpdate (R : Finset V) (roots : List V) (cap : ℕ) (s : RefFIFOState V) (b : Bool) :
    RefFIFOState V :=
  if s.found.card≥cap then s else
  match s.scan with
  | some (v,u::rest) =>
      if b=true∧v∈s.found∧u∉s.found then
        ⟨insert u s.found,s.queue++[u],some (v,rest),s.processed⟩
      else ⟨s.found,s.queue,some (v,rest),s.processed⟩
  | some (v,[]) => ⟨s.found,s.queue,none,insert v s.processed⟩
  | none =>
    match s.queue with
    | v::queue => ⟨s.found,queue,some (v,(R.erase v).toList),s.processed⟩
    | [] =>
      match roots.find? (fun v => decide (v∈R∧v∉s.found)) with
      | none => s
      | some v => ⟨insert v s.found,[v],none,s.processed⟩

theorem refFIFOUpdate_discovered_mono (R : Finset V) (roots : List V) (cap : ℕ)
    (s : RefFIFOState V) (b : Bool) : s.found⊆(refFIFOUpdate R roots cap s b).found := by
  unfold refFIFOUpdate
  split
  · exact Subset.rfl
  · split
    · split
      · exact subset_insert _ _
      · exact Subset.rfl
    · exact Subset.rfl
    · split
      · exact Subset.rfl
      · split
        · exact Subset.rfl
        · exact subset_insert _ _

theorem refFIFOQuery_anchored (cap : ℕ) (s : RefFIFOState V) (e : Finset V)
    (he : refFIFOQuery cap s=some e) : ¬Disjoint e s.found := by
  unfold refFIFOQuery at he
  split at he
  · simp at he
  · split at he
    · rename_i v u tail hscan
      split at he
      · rename_i hv
        have H := Option.some.inj he
        subst e
        intro h
        exact (disjoint_left.mp h (by simp : v∈({v,u}:Finset V))) hv
      · simp at he
    · simp at he

noncomputable def referenceFIFO (R : Finset V) (roots : List V) (cap : ℕ) :
    AnchoredExposure V (Finset V) (RefFIFOState V) where
  discovered := RefFIFOState.found
  vertices := id
  query := refFIFOQuery cap
  update := refFIFOUpdate R roots cap
  anchored := refFIFOQuery_anchored cap
  monotone := refFIFOUpdate_discovered_mono R roots cap

theorem refFIFOUpdate_cap (R : Finset V) (roots : List V) (cap : ℕ)
    (s : RefFIFOState V) (b : Bool) (hs : s.found.card≤cap) :
    (refFIFOUpdate R roots cap s b).found.card≤cap := by
  have hh : ∀ v, (insert v s.found).card≤s.found.card+1 := fun v => card_insert_le v s.found
  unfold refFIFOUpdate
  split
  · exact hs
  · rename_i H
    have hStrict : s.found.card+1≤cap := by omega
    split
    · split
      · exact (hh _).trans hStrict
      · exact hs
    · exact hs
    · split
      · exact hs
      · split
        · exact hs
        · exact (hh _).trans hStrict

theorem referenceFIFO_run_cap (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) (hs : s.found.card≤cap) :
    ((referenceFIFO R roots cap).run x n s).found.card≤cap := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    exact ih _ (refFIFOUpdate_cap R roots cap s _ hs)

theorem referenceFIFO_start_cap (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) :
    ((referenceFIFO R roots cap).run x n refFIFOStart).found.card≤cap :=
  referenceFIFO_run_cap R roots cap n x refFIFOStart (by simp [refFIFOStart])

end JSP960.CriticalQuery.Reference

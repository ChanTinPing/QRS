module

public import SATEnergyFreshSocketQueue
@[expose] public section

/-!
# The actual mate trace obeys the fresh breadth-first queue invariant

The source comes from the current physical queue, not from a new
independent record. A successful query reveals one new owner and
queues its unused child ports. A hole/old owner makes the live queue
stop, so the comparison theorem never requires a fresh dummy source.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

namespace SocketQueue
variable {S V : Type} (owner : S → V) (ports : V → List S)

def stopped (q : SocketQueue S V) (x y : S) : SocketQueue S V :=
  ⟨[],insert (owner x) (insert (owner y) q.owners)⟩

def stepQueue (q : SocketQueue S V) (edge : S × S) : SocketQueue S V :=
  match q.todo with
  | [] => stopped owner q edge.1 edge.2
  | (x,d)::tail =>
    if edge.1≠x ∨ owner edge.2∈q.owners then stopped owner q edge.1 edge.2
    else appendFresh owner ports ⟨tail,q.owners⟩ edge.2 d

theorem stopped_valid {q : SocketQueue S V} {pins : Finset S}
    (h : Valid owner pins q) (x y : S) :
    Valid owner (insert x (insert y pins)) (stopped owner q x y) := by
  refine ⟨List.nodup_nil,by simp [stopped],?_⟩
  intro p hp
  change owner p∈insert (owner x) (insert (owner y) q.owners)
  rw [mem_insert,mem_insert] at hp
  rcases hp with rfl|rfl|hp
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem (h.2.2 p hp))

theorem stepQueue_valid (hNames : ∀ v,(ports v).Nodup)
    (hOwner : ∀ v p,p∈ports v → owner p=v)
    {q : SocketQueue S V} {pins : Finset S} (h : Valid owner pins q) (e : S × S) :
    Valid owner (insert e.1 (insert e.2 pins)) (stepQueue owner ports q e) := by
  rcases q with ⟨todo,seen⟩
  rcases todo with _|⟨⟨x,d⟩,tail⟩
  · exact stopped_valid owner h e.1 e.2
  · change Valid owner (insert e.1 (insert e.2 pins))
      (if e.1≠x ∨ owner e.2∈seen then stopped owner ⟨(x,d)::tail,seen⟩ e.1 e.2 else _)
    split_ifs with hStop
    · exact stopped_valid owner h e.1 e.2
    · have hx : e.1=x := by by_contra h'; exact hStop (Or.inl h')
      have hy : owner e.2∉seen := fun he => hStop (Or.inr he)
      rw [hx]
      exact appendFresh_valid owner ports hNames hOwner hy h

def physicalQueue (q : SocketQueue S V) (trace : List (S × S)) : SocketQueue S V :=
  trace.foldl (stepQueue owner ports) q

def scheduledSource (start : SocketQueue S V) (dummy : S) (trace : List (S × S)) : S :=
  match (physicalQueue owner ports start trace).todo with
  | [] => dummy
  | (x,_)::_ => x

def pinnedByTrace (trace : List (S × S)) : Finset S :=
  trace.toFinset.image Prod.fst ∪ trace.toFinset.image Prod.snd

theorem pinnedByTrace_append (tr : List (S × S)) (e : S × S) :
    pinnedByTrace (tr ++ [e]) = insert e.1 (insert e.2 (pinnedByTrace tr)) := by
  ext x
  simp [pinnedByTrace,List.toFinset_append,or_left_comm,or_comm]

variable {A : Type} {rev : A → A} {col : S → A}

theorem actualQueue_valid (hNames : ∀ v,(ports v).Nodup)
    (hOwner : ∀ v p,p∈ports v → owner p=v)
    (start : SocketQueue S V) (h0 : Valid owner ∅ start) (dummy : S) (P : Pairing rev col)
    (n : ℕ) :
    let next := scheduledSource owner ports start dummy
    Valid owner (tracePins P next n) (physicalQueue owner ports start (mateTrace P next n)) := by
  let next := scheduledSource owner ports start dummy
  change Valid owner (tracePins P next n) (physicalQueue owner ports start (mateTrace P next n))
  change Valid owner (pinnedByTrace (mateTrace P next n)) (physicalQueue owner ports start (mateTrace P next n))
  induction n with
  | zero => simpa [mateTrace,pinnedByTrace,physicalQueue] using h0
  | succ n ih =>
    rw [mateTrace,pinnedByTrace_append]
    unfold physicalQueue
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact stepQueue_valid owner ports hNames hOwner ih _

theorem actualQueue_source_fresh (hNames : ∀ v,(ports v).Nodup)
    (hOwner : ∀ v p,p∈ports v → owner p=v)
    (start : SocketQueue S V) (h0 : Valid owner ∅ start) (dummy : S) (P : Pairing rev col)
    (n : ℕ)
    (live : (physicalQueue owner ports start (mateTrace P (scheduledSource owner ports start dummy) n)).todo≠[]) :
    scheduledSource owner ports start dummy (mateTrace P (scheduledSource owner ports start dummy) n) ∉
      tracePins P (scheduledSource owner ports start dummy) n := by
  have h := actualQueue_valid owner ports hNames hOwner start h0 dummy P n
  let q := physicalQueue owner ports start (mateTrace P (scheduledSource owner ports start dummy) n)
  change q.todo≠[] at live
  change Valid owner _ q at h
  cases he : q.todo with
  | nil => exact (live he).elim
  | cons head tail =>
    rcases head with ⟨x,d⟩
    have hx := (fresh_head owner h he).1
    unfold scheduledSource
    change (match q.todo with | [] => dummy | (x,_)::_ => x) ∉ _
    rwa [he]

#print axioms actualQueue_source_fresh
end SocketQueue
end Response.SATModel.EnergyBridge

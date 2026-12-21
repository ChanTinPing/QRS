module

public import SATEnergyDecodedMarkedStep
@[expose] public section

/-!
# Freshness invariant of the actual bounded matching queue

Visited entity names and pinned socket names are distinct data.
The queue appends only other sockets of a new owner. Consequently
each scheduled source is fresh even after arbitrary old geometry has
been revealed. If a hole or old owner is read, the finite reader may
enter a sink; no freshness claim is made for a dummy sink address.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

structure SocketQueue (S V : Type) where
  todo : List (S × ℕ)
  owners : Finset V

namespace SocketQueue
variable {S V : Type} (owner : S → V)

def Valid (pins : Finset S) (q : SocketQueue S V) : Prop :=
  (q.todo.map Prod.fst).Nodup ∧
    (∀ p∈q.todo.map Prod.fst,owner p∈q.owners ∧ p∉pins) ∧
    (∀ p∈pins,owner p∈q.owners)

def children (ports : V → List S) (y : S) (d : ℕ) : List (S × ℕ) :=
  if d=0 then []
  else ((ports (owner y)).filter (fun p => decide (p≠y))).map (fun p => (p,d-1))

def appendFresh (ports : V → List S) (q : SocketQueue S V) (y : S) (d : ℕ) : SocketQueue S V :=
  ⟨q.todo ++ children owner ports y d,insert (owner y) q.owners⟩

theorem child_names (ports : V → List S) (y : S) (d : ℕ) :
    (children owner ports y d).map Prod.fst =
      if d=0 then [] else (ports (owner y)).filter (fun p => decide (p≠y)) := by
  by_cases h : d=0
  · simp [children,h]
  · simp [children,h,List.map_map,Function.comp_def]

theorem children_nodup (ports : V → List S) (hNames : ∀ v,(ports v).Nodup) (y : S) (d : ℕ) :
    ((children owner ports y d).map Prod.fst).Nodup := by
  rw [child_names]
  split
  · exact List.nodup_nil
  · exact (hNames _).filter _

theorem child_owner (ports : V → List S) (hOwner : ∀ v p,p∈ports v → owner p=v)
    {y : S} {d : ℕ} {p : S} (hp : p∈(children owner ports y d).map Prod.fst) :
    owner p=owner y ∧ p≠y := by
  rw [child_names] at hp
  split at hp
  · exact (List.not_mem_nil hp).elim
  · simp only [List.mem_filter,decide_eq_true_eq] at hp
    exact ⟨hOwner _ _ hp.1,hp.2⟩

theorem fresh_head {pins : Finset S} {q : SocketQueue S V} (h : q.Valid owner pins)
    {x : S} {d : ℕ} {tail : List (S × ℕ)} (hx : q.todo=(x,d)::tail) :
    x∉pins ∧ owner x∈q.owners := by
  have he : x∈q.todo.map Prod.fst := by rw [hx]; simp
  exact ⟨(h.2.1 _ he).2,(h.2.1 _ he).1⟩

theorem appendFresh_valid (ports : V → List S) (hNames : ∀ v,(ports v).Nodup)
    (hOwner : ∀ v p,p∈ports v → owner p=v)
    {pins : Finset S} {old : Finset V} {tail : List (S × ℕ)}
    {x y : S} {d : ℕ} (hy : owner y∉old)
    (h : Valid owner pins ⟨(x,d)::tail,old⟩) :
    Valid owner (insert x (insert y pins)) (appendFresh owner ports ⟨tail,old⟩ y d) := by
  change ((List.map Prod.fst ((x,d)::tail)).Nodup ∧ _) at h
  simp only [List.map_cons,List.nodup_cons] at h
  have hxOwner : owner x∈old := (h.2.1 _ (by simp)).1
  have hDis : ∀ a∈tail.map Prod.fst,∀ b∈(children owner ports y d).map Prod.fst,a≠b := by
    intro p hP b hC hEq
    subst b
    have ho := (child_owner owner ports hOwner hC).1
    exact hy (ho ▸ (h.2.1 _ (List.mem_cons_of_mem _ hP)).1)
  refine ⟨?_,?_,?_⟩
  · change ((tail ++ children owner ports y d).map Prod.fst).Nodup
    rw [List.map_append,List.nodup_append]
    exact ⟨h.1.2,children_nodup owner ports hNames y d,hDis⟩
  · intro p hp
    change p∈(tail ++ children owner ports y d).map Prod.fst at hp
    rw [List.map_append,List.mem_append] at hp
    rcases hp with hp|hp
    · have hx : p≠x := fun he => h.1.1 (he ▸ hp)
      have hOld := h.2.1 p (List.mem_cons_of_mem _ hp)
      have hy' : p≠y := fun he => hy (he ▸ hOld.1)
      exact ⟨mem_insert_of_mem hOld.1,fun hp => by simp only [mem_insert,hx,hy',false_or,hOld.2] at hp⟩
    · have hc := child_owner owner ports hOwner hp
      have hx : p≠x := fun he => hy (hc.1 ▸ he.symm ▸ hxOwner)
      have hp' : p∉pins := fun hi => hy (hc.1 ▸ h.2.2 p hi)
      exact ⟨mem_insert.mpr (Or.inl hc.1),fun hp'' => by
        simp only [mem_insert,hx,hc.2,false_or,hp'] at hp''⟩
  · intro p hp
    change owner p∈insert (owner y) old
    rw [mem_insert,mem_insert] at hp
    rcases hp with rfl|rfl|hp
    · exact mem_insert_of_mem hxOwner
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (h.2.2 p hp)

#print axioms fresh_head
#print axioms appendFresh_valid
end SocketQueue
end Response.SATModel.EnergyBridge

module

public import CriticalQueryActualLateNativeCyclicPGWCanonical
public import Mathlib.Data.List.Nodup
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open scoped Classical

/-- Chronological positive FIFO rows, indexed by their already placed parent.
The same row list records offspring counts and ordered new labels. -/
def nativePgwFifoRows {V : Type*} : List (V×List V)→List V→Prop
  | [],q=>q=[]
  | (x,ys)::rows,q=>∃ t,q=x::t ∧ nativePgwFifoRows rows (t++ys)

/-- A prescribed order of each vertex's children reconstructs the whole tape
from the root order. In the application the order is the only remaining
degree-factorial freedom once the unfolded cyclic key is fixed. -/
theorem native_pgw_fifo_same_child_orders {V : Type*} (f : V→List V)
    (L L' : List (V×List V)) (Q : List V)
    (h : nativePgwFifoRows L Q) (h' : nativePgwFifoRows L' Q)
    (hf : ∀ x ys,(x,ys)∈L→ys=f x)
    (hf' : ∀ x ys,(x,ys)∈L'→ys=f x) : L=L' := by
  induction L generalizing L' Q with
  | nil =>
    change Q=[] at h
    subst Q
    cases L' with
    | nil => rfl
    | cons a L' => obtain ⟨_,hne,_⟩:=h'; cases hne
  | cons a L ih =>
    rcases a with ⟨x,ys⟩
    obtain ⟨t,ht,h⟩ := h
    subst Q
    cases L' with
    | nil => change x::t=[] at h'; cases h'
    | cons a L' =>
      rcases a with ⟨x',ys'⟩
      obtain ⟨t',htt,h'⟩ := h'
      obtain ⟨rfl,rfl⟩ := List.cons.inj htt
      have e : ys=ys' := (hf x ys (by simp)).trans ((hf' x ys' (by simp)).symm)
      subst ys'
      exact congrArg (List.cons (x,ys)) (ih _ _ h h'
        (fun a b h=>hf a b (List.mem_cons_of_mem _ h)) (fun a b h=>hf' a b (List.mem_cons_of_mem _ h)))

def nativePgwFifoCountList {V : Type*} (w : List (V×List V)) : List ℕ :=
  w.map (fun z=>z.2.length)

def nativePgwFifoBirthLabelList {V : Type*} (w : List (V×List V)) : List V :=
  (w.map Prod.snd).flatten

/-- Equality of positive decoded rows fixes both anonymous count history and
ordered label roster. The deterministic no-op suffix needs no code. -/
theorem native_pgw_fifo_count_and_label_recovery {V : Type*} (f : V→List V)
    (L L' : List (V×List V)) (Q : List V)
    (h : nativePgwFifoRows L Q) (h' : nativePgwFifoRows L' Q)
    (hf : ∀ x ys,(x,ys)∈L→ys=f x)
    (hf' : ∀ x ys,(x,ys)∈L'→ys=f x) :
    nativePgwFifoCountList L=nativePgwFifoCountList L' ∧
      Q++nativePgwFifoBirthLabelList L=Q++nativePgwFifoBirthLabelList L' := by
  rw [native_pgw_fifo_same_child_orders f L L' Q h h' hf hf']
  exact ⟨rfl,rfl⟩

/-- The two conservation laws behind the atom's powers of μ and e^(−μ):
each active parent is processed once, and exactly the new labels are appended
to the queue. -/
theorem native_pgw_fifo_conservation {V : Type*} (L : List (V×List V)) (Q : List V)
    (h : nativePgwFifoRows L Q) :
    L.length=Q.length+(nativePgwFifoCountList L).sum ∧
    (nativePgwFifoBirthLabelList L).length=(nativePgwFifoCountList L).sum := by
  induction L generalizing Q with
  | nil =>
    change Q=[] at h
    subst Q
    simp [nativePgwFifoCountList,nativePgwFifoBirthLabelList]
  | cons a L ih =>
    rcases a with ⟨x,ys⟩
    obtain ⟨t,ht,h⟩:=h
    subst Q
    obtain ⟨h₁,h₂⟩:=ih (t++ys) h
    simp only [List.length_append] at h₁
    simp only [nativePgwFifoCountList,nativePgwFifoBirthLabelList,List.map_cons,List.sum_cons,
      List.flatten_cons,List.length_append,List.length_cons] at h₂ ⊢
    change L.length=t.length+ys.length+(List.map (fun z : V×List V=>z.2.length) L).sum at h₁
    omega

#print axioms native_pgw_fifo_same_child_orders
#print axioms native_pgw_fifo_conservation
end JSP960.CriticalQuery.FixedSample


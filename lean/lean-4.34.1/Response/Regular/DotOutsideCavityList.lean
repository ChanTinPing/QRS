module

public import Response.Regular.DotOutsideCavity
public import Response.Regular.DotOutsideSocketFibre
@[expose] public section

/-! Exact product of hard occupancy masses for any list of unary queries,
with repeated labels grouped without changing the finite ensemble. -/

open Response.ER Finset
noncomputable section
namespace Response.Regular.DotOuter

variable {V : Type} [DecidableEq V] {k : ℕ}

def unaryList (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble V k) :
    List V → Ensemble V k
  | [] => E
  | i::l => advance (unary hk i a) (unaryList hk a E l)

omit [DecidableEq V] in
theorem unaryList_append (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble V k)
    (L M : List V) :
    unaryList hk a E (L++M) = unaryList hk a (unaryList hk a E M) L := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [unaryList,ih]

omit [DecidableEq V] in
theorem unaryList_perm (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble V k)
    {L M : List V} (perm : L.Perm M) :
    unaryList hk a E L = unaryList hk a E M := by
  induction perm with
  | nil => rfl
  | cons i h ih => simp [unaryList,ih]
  | swap i j l => simp only [unaryList]; exact advance_comm _ _ _
  | trans p q hp hq => exact hp.trans hq

omit [DecidableEq V] in
theorem unaryList_replicate (hk : 2 ≤ k) (a : UnitInterval) (E : Ensemble V k)
    (i : V) (d : ℕ) :
    unaryList hk a E (List.replicate d i) = repeatedUnary hk i a E d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ,unaryList,repeatedUnary,ih]

theorem cavity_product_list (hk : 2 ≤ k) (a : UnitInterval) {s : Finset V}
    (E : Ensemble V k) (x : ℝ) (g : freeAt E s x)
    (L : List V) (cover : ∀ v ∈ L, v ∈ s) :
    freeAt (unaryList hk a E L) ∅
      (x * ∏ v ∈ s, Response.Regular.Z ((1-a.val)/k) k (L.count v)) := by
  classical
  induction s using Finset.induction_on generalizing E x L with
  | empty =>
    have he : L = [] := by
      cases L with
      | nil => rfl
      | cons y L => exfalso; exact notMem_empty y (cover y (by simp))
    simpa [he,unaryList] using g
  | @insert i s hi ih =>
    let p : V → Bool := fun j => decide (j=i)
    let U := L.filter (fun j => !p j)
    let I := L.filter p
    have perm : (U++I).Perm L :=
      (List.perm_append_comm).trans (List.filter_append_perm p L)
    have exactI : I = List.replicate (L.count i) i := by simpa [I,p] using List.filter_eq i (l:=L)
    have sup : ∀ v ∈ U, v ∈ s := by
      intro v hv
      obtain ⟨hv,hn⟩ := List.mem_filter.mp hv
      have neq : v ≠ i := by simpa [p] using hn
      exact (mem_insert.mp (cover v hv)).resolve_left neq
    have same (v : V) (hv : v ∈ s) : U.count v = L.count v := by
      have ne : v ≠ i := by rintro rfl; exact hi hv
      exact List.count_filter (by simp [p,ne])
    let E' := repeatedUnary hk i a E (L.count i)
    have g' := cavity_vertex_product hk hi a E g (L.count i)
    have H := ih E' _ g' U sup
    rw [←unaryList_perm hk a E perm,unaryList_append,exactI,unaryList_replicate]
    rw [prod_insert hi]
    have gp : (∏ v ∈ s, Response.Regular.Z ((1-a.val)/k) k (U.count v)) =
        ∏ v ∈ s, Response.Regular.Z ((1-a.val)/k) k (L.count v) :=
      prod_congr rfl fun v hv => by rw [same v hv]
    rw [gp] at H
    rw [←mul_assoc]
    exact H

#print axioms cavity_product_list
end Response.Regular.DotOuter

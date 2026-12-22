module

public import CriticalQueryOrdinalBranchCap
public import CriticalQueryOrderedCountDisintegration
@[expose] public section

/-! A fixed-count script determines the full chronological schedule
of parent accesses, including the exact ordinal owner of every
sibling within a batch. No host label is used to locate an access. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def ordinalBirthIndices {W : ℕ} (T : AbstractOrdinalFIFO) (a : IntegerAction W) : List ℕ :=
  match a with
  | none => [T.known]
  | some m => List.range' T.known m.val

theorem ordinal_birth_indices_interval {W : ℕ} (T : AbstractOrdinalFIFO)
    (a : IntegerAction W) (i : ℕ) :
    i∈ordinalBirthIndices T a ↔ T.known≤ i ∧ i < (ordinalStep T a).known := by
  cases a with
  | none =>
    simp only [ordinalBirthIndices,ordinalStep,List.mem_singleton]
    omega
  | some m =>
    change i∈List.range' T.known m.val ↔ _
    rw [List.mem_range'_1]
    rfl

theorem ordinal_birth_parent_exact {W : ℕ} (T : AbstractOrdinalFIFO)
    (a : IntegerAction W) (i : ℕ) (hi : i∈ordinalBirthIndices T a) :
    (ordinalStep T a).parent i=(if a.isNone then none else T.queue.head?) := by
  rcases (ordinal_birth_indices_interval T a i).mp hi with ⟨h₀,h₁⟩
  cases a with
  | none =>
    change (if T.known≤ i ∧ i < T.known+1 then none else T.parent i)=none
    rw [ite_eq_left ⟨h₀,h₁⟩]
  | some m =>
    change (if T.known≤ i ∧ i < T.known+m.val then T.queue.head? else T.parent i)=T.queue.head?
    rw [ite_eq_left ⟨h₀,h₁⟩]

theorem ordinal_parent_of_old_position_unchanged {W : ℕ} (T : AbstractOrdinalFIFO)
    (a : IntegerAction W) (i : ℕ) (hi : i<T.known) :
    (ordinalStep T a).parent i=T.parent i := by
  have hN : ¬ (T.known≤ i) := by omega
  cases a <;> simp [ordinalStep,appendOrdinalParent,hN]

omit [DecidableEq V] in
theorem true_ordered_pop_parent_of_all_new_positions
    (W : ℕ) (T : AbstractOrdinalFIFO) (before born : List V) (d x : V)
    (m : Fin (W+3)) (hSize : T.known=before.length) (hm : m.val=born.length)
    (hInv : ordinalInvariant T) (hQ : ∃ xs,T.queue.map (fun i=>before.getD i d)=x::xs)
    (i : ℕ) (hi : i∈ordinalBirthIndices T (some m)) :
    ∃ b, (ordinalStep T (some m)).parent i=some b ∧
      (before++born).getD b d=x ∧ i∈List.range' before.length born.length := by
  obtain ⟨xs,hxs⟩:=hQ
  cases hList : T.queue with
  | nil => simp [hList] at hxs
  | cons b ys =>
    have hb : before.getD b d=x := by
      rw [hList,List.map_cons,List.cons.injEq] at hxs
      exact hxs.1
    refine ⟨b,?_,?_,?_⟩
    · rw [ordinal_birth_parent_exact T (some m) i hi,hList]
      rfl
    · have hb' : b<before.length := by
        have hh : b∈T.queue := by rw [hList]; simp
        exact hSize ▸ hInv.1 b hh
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left hb'] using hb
    · simpa only [ordinalBirthIndices,hSize,hm] using hi

#print axioms true_ordered_pop_parent_of_all_new_positions
end
end JSP960.CriticalQuery.FixedSample


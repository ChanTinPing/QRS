module

public import CriticalQueryOrdinalFIFO
@[expose] public section

/-! A capped integer transcript has bounded branching in its exact
discovery-rank forest. An active parent has no children yet; after
its batch it cannot remain in the queue. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section

def ordinalChildren (T : AbstractOrdinalFIFO) (y : ℕ) : Finset ℕ :=
  (range T.known).filter (fun j=>T.parent j=some y)

def ordinalCappedBranchInvariant (T : AbstractOrdinalFIFO) (C : ℕ) : Prop :=
  T.queue.Nodup ∧ (∀ y∈T.queue,ordinalChildren T y=∅) ∧
  ∀ y,(ordinalChildren T y).card≤C

theorem ordinal_child_set_after_root {W : ℕ} (T : AbstractOrdinalFIFO) (y : ℕ) :
    ordinalChildren (ordinalStep T (none : IntegerAction W)) y=ordinalChildren T y := by
  ext i
  simp only [ordinalChildren,mem_filter,mem_range]
  simp only [ordinalStep,appendOrdinalParent]
  constructor
  · rintro ⟨hi,hp⟩
    by_cases h : i<T.known
    · have hh : ¬(T.known≤ i ∧ i < T.known+1) := by omega
      rw [ite_eq_right hh] at hp
      exact ⟨h,hp⟩
    · have hh : T.known≤ i ∧ i < T.known+1 := by omega
      rw [ite_eq_left hh] at hp
      cases hp
  · rintro ⟨hi,hp⟩
    have hh : ¬(T.known≤ i ∧ i < T.known+1) := by omega
    erw [ite_eq_right hh]
    exact ⟨by omega,hp⟩

theorem ordinal_child_set_after_batch {W : ℕ} (T : AbstractOrdinalFIFO) (m : Fin (W+3)) (y : ℕ) :
    ordinalChildren (ordinalStep T (some m)) y=
      ordinalChildren T y∪(if T.queue.head?=some y then
        (range (T.known+m.val)).filter (fun i=>T.known≤ i) else ∅) := by
  ext i
  simp only [ordinalChildren,mem_filter,mem_range,mem_union]
  simp only [ordinalStep,appendOrdinalParent]
  by_cases h : i<T.known
  · have h' : ¬(T.known≤ i ∧ i < T.known+m.val) := by omega
    erw [ite_eq_right h']
    by_cases hh : T.queue.head?=some y
    · simp only [ite_eq_left hh,mem_filter,mem_range,h,true_and]
      have hG : ¬ (T.known ≤ i) := by omega
      simp only [hG,and_false,or_false]
      constructor
      · exact And.right
      · intro he
        exact ⟨by omega,he⟩
    · simp only [ite_eq_right hh,notMem_empty,or_false,h,true_and]
      constructor
      · exact And.right
      · intro he
        exact ⟨by omega,he⟩
  · by_cases hh : T.queue.head?=some y
    · simp only [ite_eq_left hh,mem_filter,mem_range,h,false_and,false_or]
      constructor
      · rintro ⟨hi,_⟩
        exact ⟨hi,by omega⟩
      · rintro ⟨hi,hI⟩
        simp [hi,hI,hh]
    · simp only [ite_eq_right hh,notMem_empty,h,false_and,or_false]
      constructor
      · rintro ⟨hi,hI⟩
        rw [ite_eq_left ⟨by omega,hi⟩] at hI
        exact hh hI
      · exact False.elim

theorem ordinal_branch_invariant_at_step {W : ℕ} (T : AbstractOrdinalFIFO)
    (hI : ordinalInvariant T) (C : ℕ) (a : IntegerAction W)
    (hT : ordinalCappedBranchInvariant T C) (hCap : eventTagCount a≤C) :
    ordinalCappedBranchInvariant (ordinalStep T a) C := by
  cases a with
  | none =>
    refine ⟨by simp [ordinalStep],?_,?_⟩
    · intro y hy
      change y∈[T.known] at hy
      rcases List.mem_singleton.mp hy with rfl
      rw [ordinal_child_set_after_root]
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hz,he⟩:=mem_filter.mp hz
      exact (Nat.not_lt_of_ge (Nat.le_of_lt (hI.2 z T.known he))) (mem_range.mp hz)
    · intro y
      rw [ordinal_child_set_after_root]
      exact hT.2.2 y
  | some m =>
    refine ⟨?_,?_,?_⟩
    · change (T.queue.tail++List.range' T.known m.val).Nodup
      apply List.nodup_append.mpr
      refine ⟨hT.1.tail,List.nodup_range' 1,?_⟩
      intro i hi j hj
      have h1 := hI.1 i (List.mem_of_mem_tail hi)
      have h2 := (List.mem_range'_1.mp hj).1
      omega
    · intro y hy
      change y∈T.queue.tail++List.range' T.known m.val at hy
      rw [ordinal_child_set_after_batch]
      rcases List.mem_append.mp hy with hy|hy
      · have hne : T.queue.head?≠some y := by
          intro he
          obtain ⟨zs,hz⟩ := List.head?_eq_some_iff.mp he
          rw [hz,List.tail_cons] at hy
          exact (List.nodup_cons.mp (hz ▸ hT.1)).1 hy
        rw [hT.2.1 y (List.mem_of_mem_tail hy),ite_eq_right hne,union_empty]
      · have hyN := (List.mem_range'_1.mp hy).1
        have hne : T.queue.head?≠some y := by
          intro he
          obtain ⟨zs,hz⟩ := List.head?_eq_some_iff.mp he
          have hx : y∈T.queue := by rw [hz]; simp
          exact (Nat.not_lt_of_ge hyN) (hI.1 y hx)
        rw [ite_eq_right hne,union_empty]
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz,he⟩:=mem_filter.mp hz
        have hx := hI.2 z y he
        have hz' := mem_range.mp hz
        omega
    · intro y
      rw [ordinal_child_set_after_batch]
      by_cases he : T.queue.head?=some y
      · obtain ⟨zs,hz⟩ := List.head?_eq_some_iff.mp he
        have hx : y∈T.queue := by rw [hz]; simp
        rw [hT.2.1 y hx,ite_eq_left he,empty_union]
        have hSet : (range (T.known+m.val)).filter (fun i=>T.known≤ i)=
            range (T.known+m.val)\range T.known := by
          ext i
          simp
        have hSub : range T.known⊆range (T.known+m.val) :=
          range_mono (Nat.le_add_right _ _)
        rw [hSet,card_sdiff_of_subset hSub,card_range,card_range,Nat.add_sub_cancel_left]
        exact hCap
      · rw [ite_eq_right he,union_empty]
        exact hT.2.2 y

#print axioms ordinal_branch_invariant_at_step
end
end JSP960.CriticalQuery.FixedSample


module

public import CriticalQueryPhysicalPairOrdinal
@[expose] public section

/-! Disjoint fixed ancestry chains determine a unique exact rank in
each proposed FIFO birth batch. The frozen count list, not the
realized host labels, fixes the selected ranks. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

structure OrdinalAncestryChain (F : AbstractOrdinalFIFO) (m : ℕ) where
  vertex : Fin (m+1)→ℕ
  strictly : StrictMono vertex
  parent : ∀ j : Fin m,F.parent (vertex j.succ)=some (vertex j.castSucc)

def chainPairHead {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r) : Sum (Fin l) (Fin r)→ℕ
  | .inl i => L.vertex i.castSucc
  | .inr i => R.vertex i.castSucc

def chainPairTail {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r) : Sum (Fin l) (Fin r)→ℕ
  | .inl i => L.vertex i.succ
  | .inr i => R.vertex i.succ

def chainPairOrientation {l r : ℕ} : Sum (Fin l) (Fin r)→Bool
  | .inl _ => false
  | .inr _ => true

theorem disjoint_chain_pair_heads_injective {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (hDisj : ∀ i j,L.vertex i≠R.vertex j) :
    Function.Injective (chainPairHead L R) := by
  rintro (i|i) (j|j) h
  · have eq := L.strictly.injective h
    exact congrArg Sum.inl (Fin.castSucc_injective _ eq)
  · exact False.elim (hDisj i.castSucc j.castSucc h)
  · exact False.elim (hDisj j.castSucc i.castSucc h.symm)
  · have eq := R.strictly.injective h
    exact congrArg Sum.inr (Fin.castSucc_injective _ eq)

theorem chain_pair_tail_has_head {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (q : Sum (Fin l) (Fin r)) :
    F.parent (chainPairTail L R q)=some (chainPairHead L R q) := by
  cases q with
  | inl i => exact L.parent i
  | inr i => exact R.parent i

theorem ordinal_parent_of_already_born_persists {W : ℕ}
    (old new : List (IntegerAction W)) (i : ℕ)
    (hi : i < (ordinalFromCounts old).known) :
    (ordinalFromCounts (new++old)).parent i=(ordinalFromCounts old).parent i := by
  have hMono (new : List (IntegerAction W)) :
      (ordinalFromCounts old).known≤(ordinalFromCounts (new++old)).known := by
    induction new with
    | nil => exact le_rfl
    | cons a new ih =>
      simp only [List.cons_append,ordinalFromCounts]
      refine ih.trans ?_
      cases a <;> simp [ordinalStep]
  induction new with
  | nil => rfl
  | cons a new ih =>
    simp only [List.cons_append,ordinalFromCounts]
    rw [ordinal_parent_of_old_position_unchanged _ _ _ (hi.trans_le (hMono new)),ih]

theorem disjoint_chain_pair_unique_row {W : ℕ}
    (past future : List (IntegerAction W)) (a : IntegerAction W) {l r : ℕ}
    (L : OrdinalAncestryChain (ordinalFromCounts (future++a::past)) l)
    (R : OrdinalAncestryChain (ordinalFromCounts (future++a::past)) r)
    (hDisj : ∀ i j,L.vertex i≠R.vertex j)
    (q q' : Sum (Fin l) (Fin r))
    (hq : chainPairTail L R q∈ordinalBirthIndices (ordinalFromCounts past) a)
    (hq' : chainPairTail L R q'∈ordinalBirthIndices (ordinalFromCounts past) a) :
    q=q' := by
  apply disjoint_chain_pair_heads_injective L R hDisj
  apply Option.some.inj
  have h₁ := (ordinal_birth_indices_interval (ordinalFromCounts past) a _).mp hq
  have h₂ := (ordinal_birth_indices_interval (ordinalFromCounts past) a _).mp hq'
  rw [←chain_pair_tail_has_head L R q,←chain_pair_tail_has_head L R q']
  rw [ordinal_parent_of_already_born_persists (a::past) future _ h₁.2,
    ordinal_parent_of_already_born_persists (a::past) future _ h₂.2]
  exact (ordinal_birth_parent_exact _ _ _ hq).trans (ordinal_birth_parent_exact _ _ _ hq').symm

theorem disjoint_chain_pair_row_is_pop {W : ℕ}
    (past future : List (IntegerAction W)) (a : IntegerAction W) {l r : ℕ}
    (L : OrdinalAncestryChain (ordinalFromCounts (future++a::past)) l)
    (R : OrdinalAncestryChain (ordinalFromCounts (future++a::past)) r)
    (q : Sum (Fin l) (Fin r))
    (hq : chainPairTail L R q∈ordinalBirthIndices (ordinalFromCounts past) a) :
    ∃ m : Fin (W+3),a=some m ∧
      (ordinalFromCounts past).queue.head?=some (chainPairHead L R q) := by
  have h₁ := (ordinal_birth_indices_interval (ordinalFromCounts past) a _).mp hq
  have g := chain_pair_tail_has_head L R q
  rw [ordinal_parent_of_already_born_persists (a::past) future _ h₁.2] at g
  have hh := ordinal_birth_parent_exact (ordinalFromCounts past) a _ hq
  change (ordinalFromCounts (a::past)).parent (chainPairTail L R q)=_ at hh
  rw [g] at hh
  cases a with
  | none => simp at hh
  | some m => exact ⟨m,rfl,by simpa only [Option.isNone_some,ite_false,Bool.false_eq_true] using hh.symm⟩

def ordinalPairSchedule {W : ℕ} {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (past : List (IntegerAction W)) (a : IntegerAction W) : Option (Bool×ℕ) := by
  classical
  let G (q : Sum (Fin l) (Fin r)) :=
    chainPairTail L R q∈ordinalBirthIndices (ordinalFromCounts past) a
  exact if h : ∃ q,G q then
    let q := Classical.choose h
    some (chainPairOrientation q,chainPairTail L R q-(ordinalFromCounts past).known) else none

theorem ordinal_pair_schedule_reads_exact_rank {W : ℕ}
    (past future : List (IntegerAction W)) (a : IntegerAction W) {l r : ℕ}
    (L : OrdinalAncestryChain (ordinalFromCounts (future++a::past)) l)
    (R : OrdinalAncestryChain (ordinalFromCounts (future++a::past)) r)
    (hDisj : ∀ i j,L.vertex i≠R.vertex j) (q : Sum (Fin l) (Fin r))
    (hq : chainPairTail L R q∈ordinalBirthIndices (ordinalFromCounts past) a) :
    ordinalPairSchedule L R past a=
      some (chainPairOrientation q,chainPairTail L R q-(ordinalFromCounts past).known) := by
  have hs : ∃ q,chainPairTail L R q∈ordinalBirthIndices (ordinalFromCounts past) a := ⟨q,hq⟩
  simp only [ordinalPairSchedule,dite_eq_left hs]
  rw [disjoint_chain_pair_unique_row past future a L R hDisj (Classical.choose hs) q
    (Classical.choose_spec hs) hq]

#print axioms ordinal_pair_schedule_reads_exact_rank
end
end JSP960.CriticalQuery.FixedSample

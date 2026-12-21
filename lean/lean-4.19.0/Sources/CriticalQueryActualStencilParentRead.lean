module

public import CriticalQueryActualStencilLiteralRegister
@[expose] public section

/-! A connector's next literal birth ordinal is owned by the actual
processed parent. The fixed count script determines that ownership
before any of the siblings are sampled. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem canonical_pop_action_parent
    (C : CanonicalCursor V) (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (hA : canonicalArrival C=.pop x U k hk) :
    ∃ xs,C.state.queue.current=x::xs := by
  unfold canonicalArrival at hA
  cases hQ : C.state.queue.current with
  | nil =>
    rw [hQ] at hA
    simp only at hA
    split at hA <;> cases hA
  | cons y ys =>
    have hX : y=x := by
      rw [hQ] at hA
      injection hA
    exact ⟨ys,by rw [hX]⟩

omit [Fintype V] [DecidableEq V] in
theorem canonical_pop_action_pool
    (C : CanonicalCursor V) (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (hA : canonicalArrival C=.pop x U k hk) : U=C.state.unseen := by
  obtain ⟨xs,hQ⟩:=canonical_pop_action_parent C x U k hk hA
  unfold canonicalArrival at hA
  rw [hQ] at hA
  cases hA
  rfl

omit [Fintype V] [DecidableEq V] in
theorem canonical_root_action_pool
    (C : CanonicalCursor V) (U : Finset V) (hU : U.Nonempty)
    (hA : canonicalArrival C=.root U hU) : U=C.state.unseen := by
  unfold canonicalArrival at hA
  cases hQ : C.state.queue.current with
  | nil =>
    rw [hQ] at hA
    simp only at hA
    split at hA <;> cases hA
    rfl
  | cons x xs =>
    rw [hQ] at hA
    cases hA

omit [Fintype V] [DecidableEq V] in
theorem ordinal_root_parent_none_in_frozen_script {W : ℕ}
    (past future : List (IntegerAction W))
    (k : ℕ) (hk : k=(ordinalFromCounts past).known) :
    (ordinalFromCounts (future++none::past)).parent k=none := by
  have hm : k∈ordinalBirthIndices (ordinalFromCounts past) (none : IntegerAction W) := by
    simp [ordinalBirthIndices,hk]
  have hOrd := ordinal_birth_parent_exact _ _ _ hm
  have hNew := (ordinal_birth_indices_interval _ _ _).mp hm
  rw [ordinal_parent_of_already_born_persists (none::past) future _ hNew.2]
  exact hOrd

omit [Fintype V] in
theorem ordinal_stencil_child_parent_matches_real_label {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (future : List (IntegerAction W))
    (m : Fin (W+3)) (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (hA : canonicalArrival (orderedFineCursor G T W h)=.pop x U k hk)
    (hAl : physicalCountOrdinalAligned G T W d h)
    (used : List V) (hUse : used.length<m.val)
    (v parent : ℕ) (hv : v=(chronologicalOrderedBirths h++used).length)
    (hP : (ordinalFromCounts (future++some m::h.map Prod.fst)).parent v=some parent) :
    (chronologicalOrderedBirths h++used).getD parent d=x := by
  let L := chronologicalOrderedBirths h
  let B := ordinalFromCounts (h.map Prod.fst)
  let C := orderedFineCursor G T W h
  have hBL : B.known=L.length := hAl.1
  have hAligned : B.queue.map (fun i=>L.getD i d)=active C.state.queue := hAl.2
  obtain ⟨xs,hQ⟩ := canonical_pop_action_parent C x U k hk hA
  have hV : v=B.known+used.length := by
    rw [hv,List.length_append,hBL]
  have hI : v∈ordinalBirthIndices B (some m) := by
    apply (ordinal_birth_indices_interval _ _ _).mpr
    change B.known≤ v ∧ v < B.known+m.val
    omega
  have hp := ordinal_birth_parent_exact _ _ _ hI
  have hk := (ordinal_birth_indices_interval _ _ _).mp hI
  rw [ordinal_parent_of_already_born_persists (some m::h.map Prod.fst) future _ hk.2] at hP
  change (ordinalStep B (some m)).parent v=some parent at hP
  rw [hP] at hp
  have hF : B.queue.head?=some parent := hp.symm
  obtain ⟨ys,hYs⟩:=List.head?_eq_some_iff.mp hF
  have hOld : parent<L.length := by
    rw [←hBL]
    exact (ordinal_from_counts_invariant (h.map Prod.fst)).1 parent (by change parent∈B.queue; rw [hYs]; simp)
  rw [hYs,List.map_cons,active,hQ,List.cons_append,List.cons.injEq] at hAligned
  change (L++used).getD parent d=x
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hOld,←List.getD_eq_getElem?_getD]
  exact hAligned.1

#print axioms ordinal_stencil_child_parent_matches_real_label
end
end JSP960.CriticalQuery.FixedSample

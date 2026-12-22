module

public import CriticalQueryReferenceVisibleSplice
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem TrueBFSRun.discovered_positive_and_roots (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {T F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S T ys F) (hk : liveInvariant G S T)
    (hD : T.processed⊆S) (hR : T.roots⊆T.processed∪oldActive T) :
    F.processed⊆S ∧ F.roots⊆F.processed∪oldActive F := by
  induction h with
  | nil => exact ⟨hD,hR⟩
  | cons T U F y ys hy hRun ih =>
    apply ih (hy.invariant G S hk)
    · cases hy with
      | restart => exact hD
      | pop x old hQ born hn hb =>
        apply insert_subset
        · apply hk.2.1
          simp [oldActive,active,hQ]
        · exact hD
    · cases hy with
      | restart x hQ hx hd =>
        have hA : oldActive T=∅ := by simp [oldActive,hQ]
        change insert x T.roots⊆T.processed∪oldActive (actualRestart T x)
        change insert x T.roots⊆T.processed∪(active (afterRestart 0 x)).toFinset
        rw [fifo_exact_restart]
        change insert x T.roots⊆T.processed∪{x}
        rw [hA,union_empty] at hR
        exact insert_subset (mem_union_right _ (mem_singleton_self x)) (hR.trans subset_union_left)
      | pop x old hQ born hn hb =>
        have hA : oldActive T⊆insert x (oldActive (actualPop G T x born)) := by
          intro u hu
          have ht := fifo_exact_pop T.queue born (by simp [hQ])
          change u∈insert x ((active (afterPop T.queue born)).toFinset)
          rw [ht]
          change u∈(active T.queue).toFinset at hu
          simp only [active,hQ,List.cons_append,List.tail_cons,List.toFinset_append,mem_union,mem_insert,
            List.toFinset_cons] at hu ⊢
          exact hu.imp id (fun H=>Or.inl H)
        change T.roots⊆insert x T.processed∪oldActive (actualPop G T x born)
        intro u hu
        rcases mem_union.mp (hR hu) with h|h
        · exact mem_union_left _ (mem_insert_of_mem h)
        · rcases mem_insert.mp (hA h) with rfl|h
          · exact mem_union_left _ (mem_insert_self ..)
          · exact mem_union_right _ h

/-- At a genuine empty queue, the unexposed population is exactly the
closed-neighborhood hole of the processed host labels. The remaining
number of retained labels is the exact sample quota minus processed. -/
theorem trueFIFO_empty_closed_hole (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (hS : S⊆R) {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (initialState R) ys F) (hEmpty : active F.queue=[]) :
    F.unseen=R\(F.processed∪neighborUnion G R F.processed) ∧
      S∩F.unseen=S\F.processed ∧ (S∩F.unseen).card=S.card-F.processed.card := by
  obtain ⟨hi,_,_,hU⟩ := actual_fifo_from_initial G S R hS h
  obtain ⟨hD,hR⟩ := h.discovered_positive_and_roots G S (initial_invariant G R S hS)
    (by simp [initialState]) (by simp [initialState])
  have hA : oldActive F=∅ := by simp [oldActive,hEmpty]
  rw [hA,union_empty] at hR
  have hX : F.unseen=R\(F.processed∪neighborUnion G R F.processed) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hP,hN⟩ := mem_sdiff.mp (show x∈actualUnseen G R F.processed F.roots from hU ▸ hx)
      exact mem_sdiff.mpr ⟨hP,fun hy=>(mem_union.mp hy).elim
        (fun hY=>disjoint_left.mp hi.2.2.2.2.1 hY hx) (fun hY=>hN (mem_union_right _ hY))⟩
    · intro hx
      rw [hU]
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun hY=>
        (mem_sdiff.mp hx).2 ((mem_union.mp hY).elim (fun hr=>mem_union_left _ (hR hr)) (mem_union_right _))⟩
  have hY : S∩F.unseen=S\F.processed := by
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,fun hY=>
        disjoint_left.mp hi.2.2.2.2.1 hY (mem_inter.mp hx).2⟩
    · intro hx
      obtain ⟨hxS,hxD⟩ := mem_sdiff.mp hx
      have hCov := hi.2.2.2.2.2.1 hxS
      rw [hA,union_empty] at hCov
      exact mem_inter.mpr ⟨hxS,(mem_union.mp hCov).resolve_left hxD⟩
  exact ⟨hX,hY,by rw [hY,card_sdiff_of_subset hD]⟩

theorem trueFIFO_empty_hole_slice (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (hS : S⊆R) {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (initialState R) ys F) (hEmpty : active F.queue=[])
    (hp : sliceMean R S.card (eagerWeight (fun _=>1) ys)≠0)
    (f : Finset V→ℝ) :
    sliceMean R S.card (eagerWeight f ys)/sliceMean R S.card (eagerWeight (fun _=>1) ys)=
      sliceMean (R\(F.processed∪neighborUnion G R F.processed)) (S.card-F.processed.card) f := by
  obtain ⟨_,hF,hC,_⟩ := actual_fifo_from_initial G S R hS h
  obtain ⟨hU,_,hK⟩ := trueFIFO_empty_closed_hole G R S hS h hEmpty
  rw [eager_posterior f R S.card ys hF hp,hC]
  change sliceMean F.unseen (S∩F.unseen).card f=_
  rw [hK,hU]

end
end JSP960.CriticalQuery.FixedSample

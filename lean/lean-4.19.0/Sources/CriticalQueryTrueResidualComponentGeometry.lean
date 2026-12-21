module

public import CriticalQueryTrueResidualHole
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def sampleNeighborClosed (G : SimpleGraph V) (S D : Finset V) : Prop :=
  ∀ x∈D,∀ y∈S,G.Adj x y→y∈D

/-- The connected component of v in the induced sample, expressed as
the least subset closed under genuine sample-neighbor steps. -/
def rootedSampleComponent (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter (fun x=>∀ D : Finset V,v∈D→sampleNeighborClosed G S D→x∈D)

omit [DecidableEq V] in
theorem rootedSampleComponent_root (G : SimpleGraph V) (S : Finset V) (v : V) (hv : v∈S) :
    v∈rootedSampleComponent G S v := by
  classical
  exact mem_filter.mpr ⟨hv,fun _ h _=>h⟩

omit [DecidableEq V] in
theorem rootedSampleComponent_closed (G : SimpleGraph V) (S : Finset V) (v : V) :
    sampleNeighborClosed G S (rootedSampleComponent G S v) := by
  classical
  intro x hx y hy he
  exact mem_filter.mpr ⟨hy,fun D h hc=>hc x ((mem_filter.mp hx).2 D h hc) y hy he⟩

def componentStateSafe (G : SimpleGraph V) (S : Finset V) (v : V) (T : LiveState V) : Prop :=
  T.processed⊆rootedSampleComponent G S v ∧ oldActive T⊆rootedSampleComponent G S v ∧
  v∈T.processed∪oldActive T

theorem true_empty_component_complete
    (G : SimpleGraph V) (S : Finset V) (v : V) (T : LiveState V)
    (hI : liveInvariant G S T) (hC : componentStateSafe G S v T) (hQ : active T.queue=[]) :
    T.processed=rootedSampleComponent G S v := by
  classical
  refine Subset.antisymm hC.1 ?_
  have hOld : oldActive T=∅ := by simp [oldActive,hQ]
  have hRoot : v∈T.processed := by simpa only [hOld,union_empty] using hC.2.2
  have hClose : sampleNeighborClosed G S T.processed := by
    intro x hx y hy he
    have hCov := hI.2.2.2.2.2.1 hy
    rw [hOld,union_empty] at hCov
    rcases mem_union.mp hCov with h|h
    · exact h
    · exact (hI.2.2.2.2.2.2.1 x hx y (mem_inter.mpr ⟨hy,h⟩) he).elim
  intro x hx
  exact (mem_filter.mp hx).2 _ hRoot hClose

theorem true_component_pop_safe (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (T : LiveState V) (hC : componentStateSafe G S v T)
    (x : V) (L : List V) (hQ : T.queue.current=x::L) :
    componentStateSafe G S v (actualPop G T x (children G x T.unseen S).toList) := by
  let born := children G x T.unseen S
  let C := rootedSampleComponent G S v
  have hx : x∈C := hC.2.1 (by simp [oldActive,active,hQ])
  have hCB : born⊆C := by
    intro z hz
    have H := mem_inter.mp hz
    exact rootedSampleComponent_closed G S v x hx z H.1 (mem_filter.mp H.2).2
  have hTail : (active T.queue).tail.toFinset⊆C := by
    intro z hz
    exact hC.2.1 (List.mem_toFinset.mpr ((List.tail_sublist _).subset (List.mem_toFinset.mp hz)))
  have hA : oldActive (actualPop G T x born.toList)=(active T.queue).tail.toFinset∪born := by
    unfold oldActive
    change (active (afterPop T.queue born.toList)).toFinset=_
    rw [fifo_exact_pop T.queue born.toList (by simp [hQ]),List.toFinset_append,toList_toFinset]
  refine ⟨insert_subset hx hC.1,?_⟩
  rw [hA]
  refine ⟨union_subset hTail hCB,?_⟩
  rcases mem_union.mp hC.2.2 with h|h
  · exact mem_union_left _ (mem_insert_of_mem h)
  · change v∈(active T.queue).toFinset at h
    simp only [active,hQ,List.cons_append,List.toFinset_cons,mem_insert] at h
    rcases h with rfl|h
    · exact mem_union_left _ (mem_insert_self ..)
    · apply mem_union_right
      apply mem_union_left
      simpa only [active,hQ,List.cons_append,List.tail_cons] using h

def fixedSampleComponentStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (T : LiveState V) : LiveState V :=
  match T.queue.current with
  | [] => T
  | x::_ => actualPop G T x (children G x T.unseen S).toList

theorem fixedSampleComponentStep_preserves (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (T : LiveState V) (hI : liveInvariant G S T) (hC : componentStateSafe G S v T) :
    let F := fixedSampleComponentStep G S T
    liveInvariant G S F ∧ componentStateSafe G S v F ∧
      F.processed.card=min (T.processed.card+1) (rootedSampleComponent G S v).card := by
  dsimp only
  let C := rootedSampleComponent G S v
  cases hQ : T.queue.current with
  | nil =>
    have hA : active T.queue=[] := by simp [active,hQ,hI.2.2.2.2.2.2.2 hQ]
    have hD := true_empty_component_complete G S v T hI hC hA
    simp [fixedSampleComponentStep,hQ,hI,hC,hD,Nat.min_eq_right]
  | cons x L =>
    let born := (children G x T.unseen S)
    have hx : x∈oldActive T := by simp [oldActive,active,hQ]
    have hX : x∉T.processed := fun H=>disjoint_left.mp hI.2.2.2.1 hx H
    have hB := pop_invariant G S T hI x L hQ born.toList born.nodup_toList (toList_toFinset _)
    have hSafe := true_component_pop_safe G S v T hC x L hQ
    have hCard : T.processed.card+1≤C.card := by
      have H := card_le_card (show insert x T.processed⊆C from insert_subset (hC.2.1 hx) hC.1)
      rwa [card_insert_of_not_mem hX] at H
    change liveInvariant G S (fixedSampleComponentStep G S T) ∧
      componentStateSafe G S v (fixedSampleComponentStep G S T)∧
        (fixedSampleComponentStep G S T).processed.card=min (T.processed.card+1) C.card
    rw [fixedSampleComponentStep,hQ]
    exact ⟨hB,hSafe,by change (insert x T.processed).card=_; rw [card_insert_of_not_mem hX,Nat.min_eq_left hCard]⟩

end
end JSP960.CriticalQuery.FixedSample

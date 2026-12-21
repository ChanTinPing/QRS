module

public import CriticalQueryPhysicalPairNumericRoom
@[expose] public section

/-! The coarse state needed for uniform feasibility is preserved by each
actual ordered update. The temporary S used with the deterministic FIFO
invariant is just the retained labels already seen plus this row's
successful sites; it does not impose a probability law on unseen labels. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem literal_unseen_nonadjacent_processed (G : SimpleGraph V) [DecidableRel G.Adj]
    (P H R : Finset V) (x y : V) (hx : x∈H) (hy : y∈actualUnseen G P H R) :
    ¬G.Adj x y := by
  intro he
  obtain ⟨hyP,hyN⟩:=mem_sdiff.mp hy
  apply hyN
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hyP,he⟩⟩)

omit [Fintype V] in
theorem live_extend_with_known_newborns (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : LiveState V) (P B : Finset V) (hBU : B⊆U.unseen)
    (hPop : U.unseen=actualUnseen G P U.processed U.roots)
    (hU : liveInvariant G (knownRetained U) U) :
    liveInvariant G (knownRetained U∪B) U := by
  obtain ⟨hN,hOld,hAU,hAP,hPU,_,_,hNorm⟩:=hU
  refine ⟨hN,hOld.trans subset_union_left,hAU,hAP,hPU,?_,?_,hNorm⟩
  · exact union_subset subset_union_left (hBU.trans subset_union_right)
  · intro w hw y hy hwy
    exact literal_unseen_nonadjacent_processed G P U.processed U.roots w y hw (hPop ▸ (mem_inter.mp hy).2) hwy

omit [Fintype V] in
theorem physical_live_invariant_after_supported_root (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : LiveState V) (P : Finset V) (x : V) (hx : x∈U.unseen)
    (hEmpty : U.queue.current=[])
    (hPop : U.unseen=actualUnseen G P U.processed U.roots)
    (hU : liveInvariant G (knownRetained U) U) :
    liveInvariant G (knownRetained (actualRestart U x)) (actualRestart U x) := by
  have hE : active U.queue=[] := by simp [active,hEmpty,hU.2.2.2.2.2.2.2 hEmpty]
  have hXnot : x∉U.processed := fun hh=>disjoint_left.mp hU.2.2.2.2.1 hh hx
  let S := knownRetained U∪{x}
  have hB : ({x} : Finset V)⊆U.unseen := singleton_subset_iff.mpr hx
  have hv := live_extend_with_known_newborns G U P {x} hB hPop hU
  have hX : x∈S∩U.unseen := mem_inter.mpr ⟨mem_union_right _ (mem_singleton_self x),hx⟩
  have hNow := restart_invariant G S U hv hE x hX hXnot
  rw [knownRetained_restart U x hE]
  have he : S=insert x (knownRetained U) := by ext y; simp [S,or_comm]
  exact he ▸ hNow

omit [Fintype V] in
theorem physical_live_invariant_after_supported_pop (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : LiveState V) (P : Finset V) (x : V) (old children : List V) (hOld : U.queue.current=x::old)
    (hN : children.Nodup) (hSub : children.toFinset⊆hostHits G x U.unseen)
    (hPop : U.unseen=actualUnseen G P U.processed U.roots)
    (hU : liveInvariant G (knownRetained U) U) :
    liveInvariant G (knownRetained (actualPop G U x children)) (actualPop G U x children) := by
  let B := children.toFinset
  let S := knownRetained U∪B
  have hCU : hostHits G x U.unseen⊆U.unseen := filter_subset _ _
  have hInv := live_extend_with_known_newborns G U P B (hSub.trans hCU) hPop hU
  have hDU : Disjoint (knownRetained U) U.unseen := by
    rw [knownRetained,disjoint_union_left]
    exact ⟨hU.2.2.2.2.1,hU.2.2.1⟩
  have hEqual : B=FixedSample.children G x U.unseen S := by
    ext y
    change y∈B↔y∈S∩hostHits G x U.unseen
    constructor
    · exact fun hy=>mem_inter.mpr ⟨mem_union_right _ hy,hSub hy⟩
    · intro hy
      obtain ⟨hyS,hyF⟩:=mem_inter.mp hy
      rcases mem_union.mp hyS with h | h
      · exact (disjoint_left.mp hDU h (hCU hyF)).elim
      · exact h
  rw [knownRetained_pop G U x old children hOld]
  exact pop_invariant G S U hInv x old hOld children hN hEqual

#print axioms physical_live_invariant_after_supported_pop
end
end JSP960.CriticalQuery.FixedSample

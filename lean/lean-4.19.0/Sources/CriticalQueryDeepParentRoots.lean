module

public import CriticalQueryExactFreshLoss
@[expose] public section

/-! Forced roots cannot block an old-queue candidate at depth at least
two: any retained neighbor of a root is discovered during its own
generation-zero pop. This is an invariant of the literal FIFO schedule. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def rootedNeighborDepth (G : SimpleGraph V) (T : LiveState V) : Prop :=
  (∀ r∈T.roots,r∉T.processed→T.queue=afterRestart 0 r) ∧
  (∀ r∈T.roots,∀ y∈T.queue.current,G.Adj r y→T.queue.generation≤1) ∧
  (∀ r∈T.roots,∀ y∈T.queue.next,G.Adj r y→T.queue.generation=0)

theorem rootedNeighborDepth_step (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T U : LiveState V} {o : Observation V} (h : TrueBFSStep G S T o U)
    (hInv : liveInvariant G S T) (hR : rootedNeighborDepth G T) : rootedNeighborDepth G U := by
  cases h with
  | restart x hE hX hD =>
    constructor
    · intro r hr hNot
      change r∈insert x T.roots at hr
      change r∉T.processed at hNot
      rcases mem_insert.mp hr with he|he
      · subst r
        rfl
      · have ht := hR.1 r he hNot
        rw [ht,fifo_exact_restart] at hE
        simp at hE
    · simp [actualRestart,afterRestart]
  | pop x old hX born hNd hBirth =>
    have hBorn (r : V) (hr : r∈T.roots) (y : V) (hy : y∈born) (ha : G.Adj r y) :
        T.queue.generation=0 := by
      have hS : y∈S∩T.unseen := by
        have hy' := List.mem_toFinset.mpr hy
        rw [hBirth] at hy'
        obtain ⟨ha,hb⟩ := mem_inter.mp hy'
        exact mem_inter.mpr ⟨ha,(mem_filter.mp hb).1⟩
      by_cases hd : r∈T.processed
      · exact (hInv.2.2.2.2.2.2.1 r hd y hS ha).elim
      · rw [hR.1 r hr hd]; rfl
    constructor
    · intro r hr hNot
      change r∈T.roots at hr
      change r∉insert x T.processed at hNot
      have ht := hR.1 r hr (fun hh=>hNot (mem_insert_of_mem hh))
      have hxr : x=r := by
        have he := congrArg Queue.current ht
        rw [hX] at he
        exact (List.cons.inj he).1
      exact (hNot (mem_insert.mpr (Or.inl hxr.symm))).elim
    · cases old with
      | nil =>
        constructor
        · intro r hr y hy ha
          change r∈T.roots at hr
          change y∈(afterPop T.queue born).current at hy
          simp only [afterPop,hX,List.isEmpty_nil,if_true,List.mem_append] at hy
          have hgen := hy.elim (fun hz=>hR.2.2 r hr y hz ha) (fun hz=>hBorn r hr y hz ha)
          change (afterPop T.queue born).generation≤1
          simp [afterPop,hX,hgen]
        · intro r hr y hy
          change y∈(afterPop T.queue born).next at hy
          simp [afterPop,hX] at hy
      | cons u rest =>
        constructor
        · intro r hr y hy ha
          change r∈T.roots at hr
          change y∈(afterPop T.queue born).current at hy
          simp only [afterPop,hX,List.isEmpty_cons,if_false] at hy
          have hd : y∈T.queue.current := by rw [hX]; exact List.mem_cons_of_mem _ hy
          change (afterPop T.queue born).generation≤1
          simpa only [afterPop,hX,List.isEmpty_cons,if_false] using hR.2.1 r hr y hd ha
        · intro r hr y hy ha
          change r∈T.roots at hr
          change y∈(afterPop T.queue born).next at hy
          simp [afterPop,hX,List.mem_append] at hy
          have he := hy.elim (fun hz=>hR.2.2 r hr y hz ha) (fun hz=>hBorn r hr y hz ha)
          change (afterPop T.queue born).generation=0
          simpa only [afterPop,hX,List.isEmpty_cons,if_false] using he

theorem actual_root_neighbor_depth (G : SimpleGraph V) [DecidableRel G.Adj]
    {P S : Finset V} {K : ℕ} (C : TrueChronology G P S K) (hS : S⊆P) (i : ℕ) (hi : i≤K) :
    rootedNeighborDepth G (C.state i) := by
  induction i with
  | zero => simp [C.initial,rootedNeighborDepth,initialState]
  | succ i ih =>
    exact rootedNeighborDepth_step G S (C.transitions i hi) (C.invariant hS i (by omega))
      (ih (by omega))

theorem actual_deep_parent_avoids_forced_roots [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {P S : Finset V} {K : ℕ} (C : TrueChronology G P S K)
    (hS : S⊆P) (i : ℕ) (hi : i≤K) (x : V)
    (hx : x∈(C.state i).queue.current) (hDeep : 2≤(C.state i).queue.generation) :
    Disjoint (neighbors G x) (C.state i).roots := by
  apply disjoint_left.mpr
  intro r hAdj hr
  have hp : G.Adj x r := (mem_filter.mp hAdj).2
  have ht := (actual_root_neighbor_depth G C hS i hi).2.1 r hr x hx hp.symm
  omega

#print axioms actual_deep_parent_avoids_forced_roots
end
end JSP960.CriticalQuery.FixedSample

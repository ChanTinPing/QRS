module

public import CriticalQueryActualLateAdmissibleStep
public import CriticalQueryExactFreshLoss
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def literalRootSafety (G : SimpleGraph V) (S : LiveState V) : Prop :=
  (∀ x∈S.roots,x∉S.processed →
    S.queue.generation=0 ∧ S.queue.current=[x] ∧ S.queue.next=[]) ∧
  (2≤S.queue.generation → ∀ x∈S.queue.current,∀ z∈S.roots, ¬G.Adj x z) ∧
  (1≤S.queue.generation → ∀ x∈S.queue.next,∀ z∈S.roots, ¬G.Adj x z)

theorem literal_root_safety_physical_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (S U : LiveState V) (a : IntegerAction W) (o : OrderedArrival W V)
    (hStep : LiteralLatePhysicalStep G W S a o U)
    (hInv : literalRootSafety G S)
    (hU : S.unseen=actualUnseen G univ S.processed S.roots) :
    literalRootSafety G U := by
  cases hStep with
  | restart x hNow hX =>
    refine ⟨?_,?_,?_⟩
    · intro y hy hNot
      change y∈insert x S.roots at hy
      rcases mem_insert.mp hy with rfl|hy
      · simp [actualRestart,afterRestart]
      · have he := (hInv.1 y hy hNot).2.1
        rw [hNow] at he
        cases he
    · simp [actualRestart,afterRestart]
    · simp [actualRestart,afterRestart]
  | pop x xs k a hNow hA =>
    let B := drawnOrderList k.val a
    have hProc : S.roots⊆insert x S.processed := by
      intro y hy
      by_cases hp : y∈S.processed
      · exact mem_insert_of_mem hp
      · have hQ := (hInv.1 y hy hp).2.1
        rw [hNow] at hQ
        simp only [List.cons.injEq] at hQ
        simp [hQ.1]
    have hBirth (hG : 1≤S.queue.generation) :
        ∀ y∈B,∀ z∈S.roots,¬G.Adj y z := by
      intro y hy z hz e
      have hzP : z∈S.processed := by
        by_cases hn : z∈S.processed
        · exact hn
        · have he : S.queue.generation=0 := (hInv.1 z hz hn).1
          omega
      have hY : y∈S.unseen := by
        obtain ⟨_,_,hSub⟩:=ordered_draw_admissible_geometry _ _ _ hA
        have hy' : y∈drawnOrderFinset k.val a := by
          rw [drawnOrderFinset_eq_list]
          exact List.mem_toFinset.mpr hy
        exact (mem_filter.mp (hSub hy')).1
      rw [hU] at hY
      exact (mem_sdiff.mp hY).2 (mem_union_right _
        (mem_biUnion.mpr ⟨z,hzP,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩))
    have hRoot : ∀ y∈(actualPop G S x B).roots,y∉(actualPop G S x B).processed →
        (actualPop G S x B).queue.generation=0 ∧ (actualPop G S x B).queue.current=[y] ∧
        (actualPop G S x B).queue.next=[] := by
      exact fun y hy hNo=>False.elim (hNo (hProc hy))
    refine ⟨hRoot,?_,?_⟩
    · intro hGen y hy z hz
      change 2≤(actualPop G S x B).queue.generation at hGen
      cases xs with
      | nil =>
        have he : (actualPop G S x B).queue.generation=S.queue.generation+1 := by simp [actualPop,afterPop,hNow]
        have hG : 1≤S.queue.generation := by omega
        have hy' : y∈S.queue.next++B := by simpa only [actualPop,afterPop,hNow,List.isEmpty_nil,ite_true] using hy
        rcases List.mem_append.mp hy' with h|h
        · exact hInv.2.2 hG y h z hz
        · exact hBirth hG y h z hz
      | cons w ws =>
        have he : (actualPop G S x B).queue.generation=S.queue.generation := by simp [actualPop,afterPop,hNow]
        have hG : 2≤S.queue.generation := by omega
        have hy' : y∈w::ws := by simpa only [actualPop,afterPop,hNow,List.isEmpty_cons,ite_false] using! hy
        exact hInv.2.1 hG y (hNow.symm ▸ List.mem_cons_of_mem _ hy') z hz
    · intro hGen y hy z hz
      change 1≤(actualPop G S x B).queue.generation at hGen
      cases xs with
      | nil => simp [actualPop,afterPop,hNow] at hy
      | cons w ws =>
        have he : (actualPop G S x B).queue.generation=S.queue.generation := by simp [actualPop,afterPop,hNow]
        have hG : 1≤S.queue.generation := by omega
        have hy' : y∈S.queue.next++B := by
          simpa only [actualPop,afterPop,hNow,List.isEmpty_cons,ite_false] using! hy
        rcases List.mem_append.mp hy' with h|h
        · exact hInv.2.2 hG y h z hz
        · exact hBirth hG y h z hz

theorem literal_root_exclusion_of_deep_parent (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : LiveState V) (x y : V) (xs : List V)
    (hNow : S.queue.current=x::xs) (hGen : 2≤S.queue.generation)
    (hInv : literalRootSafety G S) :
    Disjoint (neighbors G x∩neighbors G y) S.roots := by
  rw [disjoint_left]
  intro z hz hR
  have hx : x∈S.queue.current := by simp [hNow]
  exact hInv.2.1 hGen x hx z hR ((mem_filter.mp (mem_inter.mp hz).1).2)

#print axioms literal_root_safety_physical_step
#print axioms literal_root_exclusion_of_deep_parent
end
end JSP960.CriticalQuery.FixedSample

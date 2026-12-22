module

public import CriticalQueryTrueResidualForestChordExpandedRoster
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem forest_chart_chain_change_parent (A B : ForestMarkedChart V X) (l : List V)
    (p q : Option V) (h : forestChartChain A p l q)
    (he : ∀ v∈l,B.parent v=A.parent v) :
    forestChartChain B p l q := by
  induction l generalizing p with
  | nil => exact h
  | cons i l ih =>
    exact ⟨(he i List.mem_cons_self).trans h.1,
      ih _ h.2 (fun v hv=>he v (List.mem_cons_of_mem _ hv))⟩

theorem forest_chart_ancestor_same_root (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (rank : V→ℕ) (hC : C.Valid H T rank)
    (l : List V) (p q : V) (h : forestChartChain C (some p) l (some q))
    (ht : ∀ v∈l,v∈T) :
    forestChartRoot C rank q=forestChartRoot C rank p := by
  induction l generalizing p with
  | nil => exact congrArg (forestChartRoot C rank) (Option.some.inj h).symm
  | cons i l ih =>
    exact (ih i h.2 (fun v hv=>ht v (List.mem_cons_of_mem _ hv))).trans
      (forest_chart_parent_same_piece C H T rank hC i (ht i List.mem_cons_self) p h.1).symm

omit [DecidableEq V] in
theorem forest_chart_root_at_none (C : ForestMarkedChart V X) (rank : V→ℕ)
    (i : V) (h : C.parent i=none) : forestChartRoot C rank i=i := by
  unfold forestChartRoot
  rw [forestChartRootFuel,h]
  rfl

/-- Inserting the physical interiors of the retained links cannot merge
different pieces or split original markers that were in the same piece. -/
theorem forest_cut_expanded_same_mark_root (A C : ForestMarkedChart V X) (H : Finset X)
    (S T J : Finset V) (w : V→List V) (rank : V→ℕ)
    (hC : C.Valid H T rank) (hA : A.Valid H S rank)
    (hTrace : A.Traces C H T w) (μ : V→X→ℝ)
    (hS : forestExpandedCutSet C T J w⊆S)
    (hμ : ∀ i∈T,i∈J → ∑ x∈H,μ i x=1) (i : V) (hi : i∈T) :
    forestChartRoot (forestExpandedCutChart A C T J μ) rank i =
      forestChartRoot (C.cut J μ) rank i := by
  classical
  let U := forestExpandedCutSet C T J w
  let B := forestExpandedCutChart A C T J μ
  let D := C.cut J μ
  have hB := forest_expanded_cut_valid A C H S T J w rank hC hA hTrace μ hS hμ
  have hD := forest_chart_cut_valid C H T J μ rank hC hμ
  have hm : ∀ n i,i∈T → rank i=n → forestChartRoot B rank i=forestChartRoot D rank i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi hn
      by_cases hKeep : i∈J ∨ C.parent i=none
      · have hBnone : B.parent i=none := by simp [B,forestExpandedCutChart,hi,hKeep]
        have hDnone : D.parent i=none := by
          rcases hKeep with hJ|hN
          · simp [D,ForestMarkedChart.cut,hJ]
          · simp [D,ForestMarkedChart.cut,hN]
        rw [forest_chart_root_at_none B rank i hBnone,forest_chart_root_at_none D rank i hDnone]
      · have hJ : i∉J := fun h=>hKeep (Or.inl h)
        cases hp : C.parent i with
        | none => exact False.elim (hKeep (Or.inr hp))
        | some a =>
          obtain ⟨ha,hr⟩ := hC.1 i hi a hp
          obtain ⟨he,_,hOff⟩ := forest_chart_trace_drop_last A C H T w hTrace i hi
          have hW : ∀ v∈w i, v∈U ∧ ¬(v∈T ∧ (v∈J ∨ C.parent v=none)) := by
            intro v hv
            rw [←he,List.mem_append] at hv
            rcases hv with hv|hv
            · refine ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,hi,?_⟩),fun h=>hOff v hv h.1⟩
              apply List.mem_toFinset.mpr
              simpa [forestCutExpansionSlots,hKeep] using List.mem_reverse.mpr hv
            · have he' : v=i := List.mem_singleton.mp hv
              subst v
              exact ⟨mem_union_left _ hi,fun h=>hKeep h.2⟩
          have hChain := (hTrace.1 i hi).2.2.1
          rw [hp] at hChain
          have hChain' := forest_chart_chain_change_parent A B (w i) (some a) (some i) hChain
            (fun v hv=>by simp [B,forestExpandedCutChart,(hW v hv).2])
          have hRoot := forest_chart_ancestor_same_root B H U rank hB (w i) a i hChain'
            (fun v hv=>(hW v hv).1)
          have hDP : D.parent i=some a := by simp [D,ForestMarkedChart.cut,hJ,hp]
          rw [hRoot,ih (rank a) (hn ▸ hr) a ha rfl,
            forest_chart_parent_same_piece D H T rank hD i hi a hDP]
  exact hm (rank i) i hi rfl
end
end JSP960.CriticalQuery.FixedSample

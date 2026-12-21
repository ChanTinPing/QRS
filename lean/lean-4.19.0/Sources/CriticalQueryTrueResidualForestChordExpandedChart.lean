module

public import CriticalQueryTrueResidualForestChordAllExpanded
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem forest_chart_chain_predecessor (A : ForestMarkedChart V X)
    (l : List V) (p q : Option V) (h : forestChartChain A p l q)
    (v a : V) (hv : v∈l) (ha : A.parent v=some a) :
    p=some a ∨ a∈l := by
  induction l generalizing p with
  | nil => simp at hv
  | cons i l ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · exact Or.inl (h.1.symm.trans ha)
    · rcases ih (some i) h.2 hv with he|he
      · exact Or.inr (List.mem_cons.mpr (Or.inl (Option.some.inj he).symm))
      · exact Or.inr (List.mem_cons_of_mem _ he)

def forestExpandedCutSet (C : ForestMarkedChart V X) (T J : Finset V)
    (w : V→List V) : Finset V :=
  T ∪ T.biUnion (fun i=>(forestCutExpansionSlots C J w i).toFinset)

def forestExpandedCutChart (A C : ForestMarkedChart V X) (T J : Finset V) (μ : V→X→ℝ) :
    ForestMarkedChart V X :=
  ⟨fun i=>if i∈T ∧ (i∈J ∨ C.parent i=none) then none else A.parent i,
    fun i p x=>if i∈T ∧ (i∈J ∨ C.parent i=none) then (C.cut J μ).row i none x else A.row i p x⟩

theorem forest_expanded_cut_real_row (A C : ForestMarkedChart V X)
    (T J : Finset V) (μ : V→X→ℝ) (i a : V)
    (h : (forestExpandedCutChart A C T J μ).parent i=some a) :
    (forestExpandedCutChart A C T J μ).row i=A.row i := by
  by_cases hi : i∈T ∧ (i∈J ∨ C.parent i=none)
  · simp [forestExpandedCutChart,hi] at h
  · simp [forestExpandedCutChart,hi]

/-- The re-expanded mark-and-internal set is closed under its physical
parents. Root rows are reset only at the cut vertices or original
compressed roots. -/
theorem forest_expanded_cut_valid (A C : ForestMarkedChart V X) (H : Finset X)
    (S T J : Finset V) (w : V→List V) (rank : V→ℕ)
    (hC : C.Valid H T rank) (hA : A.Valid H S rank)
    (hTrace : A.Traces C H T w) (μ : V→X→ℝ)
    (hS : forestExpandedCutSet C T J w⊆S)
    (hμ : ∀ i∈T,i∈J → ∑ x∈H,μ i x=1) :
    (forestExpandedCutChart A C T J μ).Valid H (forestExpandedCutSet C T J w) rank := by
  classical
  let U := forestExpandedCutSet C T J w
  let B := forestExpandedCutChart A C T J μ
  have hWord (i : V) (hi : i∈T) (hn : ¬(i∈J ∨ C.parent i=none)) :
      ∀ v∈w i,v∈U := by
    obtain ⟨he,_,_⟩:=forest_chart_trace_drop_last A C H T w hTrace i hi
    intro v hv
    rw [←he,List.mem_append] at hv
    rcases hv with hv|hv
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr ?_⟩
      simpa [forestCutExpansionSlots,hn] using List.mem_reverse.mpr hv
    · have hvi : v=i := List.mem_singleton.mp hv
      exact mem_union_left _ (hvi ▸ hi)
  change B.Valid H U rank
  constructor
  · intro v hv a ha
    have hSkip : ¬(v∈T ∧ (v∈J ∨ C.parent v=none)) := by
      intro h
      simp [B,forestExpandedCutChart,h] at ha
    have ha' : A.parent v=some a := by simpa [B,forestExpandedCutChart,hSkip] using ha
    refine ⟨?_,(hA.1 v (hS hv) a ha').2⟩
    have hFind : ∃ i∈T,¬(i∈J ∨ C.parent i=none) ∧ v∈w i := by
      rcases mem_union.mp hv with hv|hv
      · exact ⟨v,hv,fun h=>hSkip ⟨hv,h⟩,
          forest_chart_chain_terminal_mem A _ (w v) v (hTrace.1 v hv).2.1 (hTrace.1 v hv).2.2.1⟩
      · obtain ⟨i,hi,ht⟩:=mem_biUnion.mp hv
        have hm := List.mem_toFinset.mp ht
        by_cases hh : i∈J ∨ C.parent i=none
        · simp [forestCutExpansionSlots,hh] at hm
        · have hl : v∈(w i).dropLast :=
            List.mem_reverse.mp (by simpa [forestCutExpansionSlots,hh] using hm)
          exact ⟨i,hi,hh,List.dropLast_subset _ hl⟩
    obtain ⟨i,hi,hKeep,hv⟩:=hFind
    rcases forest_chart_chain_predecessor A (w i) (C.parent i) (some i)
      (hTrace.1 i hi).2.2.1 v a hv ha' with he|he
    · exact mem_union_left _ (hC.1 i hi a he).1
    · exact hWord i hi hKeep a he
  · intro i hi p hp
    by_cases h : i∈T ∧ (i∈J ∨ C.parent i=none)
    · simpa [B,forestExpandedCutChart,h] using (forest_chart_cut_valid C H T J μ rank hC hμ).2 i h.1 none trivial
    · simpa [B,forestExpandedCutChart,h] using hA.2 i (hS hi) p hp
end
end JSP960.CriticalQuery.FixedSample

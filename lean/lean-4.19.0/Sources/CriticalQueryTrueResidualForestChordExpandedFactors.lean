module

public import CriticalQueryTrueResidualForestChordExpandedChart
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

def forestCutExpandedWord (C : ForestMarkedChart V X) (J : Finset V)
    (w : V→List V) (i : V) : List V :=
  (forestCutExpansionSlots C J w i).reverse++[i]

theorem forest_expand_trace_factor_list (A C : ForestMarkedChart V X) (T J : Finset V)
    (μ : V→X→ℝ) (w : List V) (p q : Option V) (h : forestChartChain A p w q)
    (hKeep : ∀ i∈w,¬(i∈T ∧ (i∈J ∨ C.parent i=none))) (f : V→X) :
    forestTraceWeight A f (p.map f) w =
      (w.map (fun i=>(forestExpandedCutChart A C T J μ).factor none f i)).prod := by
  induction w generalizing p with
  | nil => simp [forestTraceWeight]
  | cons i w ih =>
    have hn := hKeep i List.mem_cons_self
    obtain ⟨hp,ht⟩ := h
    rw [forestTraceWeight]
    have h' := ih (some i) ht (fun j hj=>hKeep j (List.mem_cons_of_mem _ hj))
    change forestTraceWeight A f (some (f i)) w = _ at h'
    rw [h']
    have hh : (forestExpandedCutChart A C T J μ).factor none f i=A.row i (p.map f) (f i) := by
      simp only [ForestMarkedChart.factor,forestExpandedCutChart,hn,ite_false,hp]
      cases p <;> rfl
    rw [List.map_cons,List.prod_cons,hh]

theorem forest_expand_one_word_factors (A C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (μ : V→X→ℝ) (w : V→List V)
    (hTrace : A.Traces C H T w) (i : V) (hi : i∈T) (f : V→X) :
    forestCutExpansionFactor A C J μ w f i =
      ((forestCutExpandedWord C J w i).map
        (fun j=>(forestExpandedCutChart A C T J μ).factor none f j)).prod := by
  by_cases hJ : i∈J
  · simp [forestCutExpandedWord,forestCutExpansionSlots,forestCutExpansionFactor,hJ,
      ForestMarkedChart.factor,forestExpandedCutChart,ForestMarkedChart.cut,hi]
  · cases hp : C.parent i with
    | none =>
      simp [forestCutExpandedWord,forestCutExpansionSlots,forestCutExpansionFactor,hJ,hp,
        ForestMarkedChart.factor,forestExpandedCutChart,ForestMarkedChart.cut,hi]
    | some a =>
      have hKeep : ¬(i∈J ∨ C.parent i=none) := by simp [hJ,hp]
      obtain ⟨hW,_,hOff⟩ := forest_chart_trace_drop_last A C H T w hTrace i hi
      have hWord :
          forestCutExpandedWord C J w i=w i := by
        simpa [forestCutExpandedWord,forestCutExpansionSlots,hKeep] using hW
      have hN : ∀ j∈w i,¬(j∈T ∧ (j∈J ∨ C.parent j=none)) := by
        intro j hj h
        rw [←hW,List.mem_append] at hj
        rcases hj with hj|hj
        · exact hOff j hj h.1
        · exact hKeep ((List.mem_singleton.mp hj) ▸ h.2)
      rw [hWord]
      have hPath := (hTrace.1 i hi).2.2.1
      rw [hp] at hPath
      simpa [forestCutExpansionFactor,hJ,hp] using
        forest_expand_trace_factor_list A C T J μ (w i) (some a) (some i) hPath hN f

theorem forest_expand_all_word_factors (A C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (μ : V→X→ℝ) (w : V→List V)
    (hTrace : A.Traces C H T w) (B : List V) (hB : ∀ i∈B,i∈T) (f : V→X) :
    (B.map (forestCutExpansionFactor A C J μ w f)).prod =
      ((B.flatMap (forestCutExpandedWord C J w)).map
        (fun j=>(forestExpandedCutChart A C T J μ).factor none f j)).prod := by
  induction B with
  | nil => rfl
  | cons i B ih =>
    rw [List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,List.prod_append,
      forest_expand_one_word_factors A C H T J μ w hTrace i (hB i List.mem_cons_self) f]
    rw [ih (fun j hj=>hB j (List.mem_cons_of_mem _ hj))]
end
end JSP960.CriticalQuery.FixedSample

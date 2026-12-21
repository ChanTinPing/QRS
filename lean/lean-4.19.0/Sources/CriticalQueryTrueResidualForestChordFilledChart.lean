module

public import CriticalQueryTrueResidualForestChordEventGuard
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem forest_chain_nodes_not_root (A : ForestMarkedChart V X) (l : List V)
    (p : V) (q : Option V) (h : forestChartChain A (some p) l q)
    (i : V) (hi : i∈l) : A.parent i≠none := by
  induction l generalizing p with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [h.1]
      exact Option.some_ne_none _
    · exact ih j h.2 hi

theorem forest_expanded_cut_root_only_reset (A C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (w : V→List V) (hTrace : A.Traces C H T w) (μ : V→X→ℝ)
    (i : V) (hi : i∈forestExpandedCutSet C T J w)
    (hp : (forestExpandedCutChart A C T J μ).parent i=none) :
    i∈T ∧ (i∈J ∨ C.parent i=none) := by
  by_contra hn
  have hp' : A.parent i=none := by simpa [forestExpandedCutChart,hn] using hp
  rcases mem_union.mp hi with hi|hi
  · cases hC : C.parent i with
    | none => exact hn ⟨hi,Or.inr hC⟩
    | some a =>
      have hPath := (hTrace.1 i hi).2.2.1
      rw [hC] at hPath
      have hw := forest_chart_chain_terminal_mem A _ (w i) i (hTrace.1 i hi).2.1 hPath
      exact forest_chain_nodes_not_root A (w i) a _ hPath i hw hp'
  · obtain ⟨j,hj,hmem⟩:=mem_biUnion.mp hi
    have hh := List.mem_toFinset.mp hmem
    cases hC : C.parent j with
    | none => simp [forestCutExpansionSlots,hC] at hh
    | some a =>
      by_cases hJ : j∈J
      · simp [forestCutExpansionSlots,hJ] at hh
      · have hw : i∈w j := List.dropLast_subset _ (List.mem_reverse.mp (by
          simpa [forestCutExpansionSlots,hJ,hC] using hh))
        have hPath := (hTrace.1 j hj).2.2.1
        rw [hC] at hPath
        exact forest_chain_nodes_not_root A (w j) a _ hPath i hw hp'

/-- Fill unused rows by the physical one-step law or root marginal. -/
def forestExpandedFilledChart (A C : ForestMarkedChart V X) (T J : Finset V)
    (μ : V→X→ℝ) : ForestMarkedChart V X :=
  ⟨(forestExpandedCutChart A C T J μ).parent,fun i p=>p.elim (μ i) (fun y=>A.row i (some y))⟩

theorem forest_expanded_filled_factor (A C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (w : V→List V) (hTrace : A.Traces C H T w) (μ : V→X→ℝ)
    (hRoot : ∀ i∈T,C.parent i=none → C.row i none=μ i)
    (i : V) (hi : i∈forestExpandedCutSet C T J w) (f : V→X) :
    (forestExpandedFilledChart A C T J μ).factor none f i=
      (forestExpandedCutChart A C T J μ).factor none f i := by
  classical
  let B := forestExpandedCutChart A C T J μ
  cases hp : B.parent i with
  | none =>
    have hh := forest_expanded_cut_root_only_reset A C H T J w hTrace μ i hi hp
    unfold ForestMarkedChart.factor
    change (forestExpandedFilledChart A C T J μ).row i
      ((B.parent i).elim none (fun j=>some (f j))) (f i) = _
    rw [hp]
    change μ i (f i)=B.row i none (f i)
    -- The definally guarded input is rewritten through the declared root.
    simp only [B,forestExpandedCutChart,hh,if_true,ForestMarkedChart.cut]
    by_cases hJ : i∈J
    · simp [hJ]
    · have hC : C.parent i=none := hh.2.resolve_left hJ
      simp [hJ,hRoot i hh.1 hC]
  | some a =>
    have hRow := forest_expanded_cut_real_row A C T J μ i a hp
    unfold ForestMarkedChart.factor
    change (forestExpandedFilledChart A C T J μ).row i ((B.parent i).elim none (fun j=>some (f j))) (f i) = _
    rw [hp,hRow]
    rfl

theorem forest_expanded_filled_valid (A C : ForestMarkedChart V X) (H : Finset X)
    (S T J : Finset V) (w : V→List V) (rank : V→ℕ)
    (hC : C.Valid H T rank) (hA : A.Valid H S rank)
    (hTrace : A.Traces C H T w) (μ : V→X→ℝ)
    (hS : forestExpandedCutSet C T J w⊆S)
    (hμ : ∀ i∈forestExpandedCutSet C T J w, ∑ x∈H,μ i x=1) :
    (forestExpandedFilledChart A C T J μ).Valid H (forestExpandedCutSet C T J w) rank := by
  refine ⟨(forest_expanded_cut_valid A C H S T J w rank hC hA hTrace μ hS
    (fun i hi _=>hμ i (mem_union_left _ hi))).1,?_⟩
  intro i hi p hp
  cases p with
  | none => exact hμ i hi
  | some y => exact hA.2 i (hS hi) (some y) hp
end
end JSP960.CriticalQuery.FixedSample

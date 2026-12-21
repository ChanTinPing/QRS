module

public import CriticalQueryTrueResidualForestChordActualWitnessBound
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

/-- A genuine parent included in the marker roster cannot disappear
inside the compressed trace of its child. Consequently the trace is
one physical edge and is never cut by a threshold at least two. -/
theorem forest_trace_keeps_marked_parent (A C : ForestMarkedChart V X)
    (H : Finset X) (T : Finset V) (w : V→List V)
    (hTrace : A.Traces C H T w) (i j : V) (hi : i∈T) (hj : j∈T)
    (hp : A.parent i=some j) :
    w i=[i] ∧ C.parent i=some j := by
  obtain ⟨hE,_,hOff⟩ := forest_chart_trace_drop_last A C H T w hTrace i hi
  have hChain := (hTrace.1 i hi).2.2.1
  rw [←hE] at hChain
  obtain ⟨hA,_⟩ := (forest_chart_chain_snoc A (C.parent i) (some i) (w i).dropLast i).mp hChain
  rw [hp] at hA
  have hPre : (w i).dropLast=[] := by
    by_contra hn
    exact hOff j (forest_chart_chain_terminal_mem A _ _ j hn hA) hj
  rw [hPre] at hE hA
  exact ⟨hE.symm,hA⟩

theorem forest_marked_parent_same_cut_piece (A C : ForestMarkedChart V X)
    (H : Finset X) (T J : Finset V) (w : V→List V)
    (hTrace : A.Traces C H T w) (rank : V→ℕ) (hC : C.Valid H T rank)
    (μ : V→X→ℝ) (hμ : ∀ i∈T,i∈J → ∑ x∈H,μ i x=1)
    (hJ : ∀ i∈J,2≤(w i).length) (i j : V) (hi : i∈T) (hj : j∈T)
    (hp : A.parent i=some j) :
    forestChartRoot (C.cut J μ) rank i=forestChartRoot (C.cut J μ) rank j := by
  obtain ⟨hw,hCpar⟩:=forest_trace_keeps_marked_parent A C H T w hTrace i j hi hj hp
  have hn : i∉J := by
    intro h
    have h2 := hJ i h
    rw [hw,List.length_singleton] at h2
    omega
  have hCP : (C.cut J μ).parent i=some j := by simp [ForestMarkedChart.cut,hn,hCpar]
  exact (forest_chart_parent_same_piece (C.cut J μ) H T rank
    (forest_chart_cut_valid C H T J μ rank hC hμ) i hi j hCP).symm
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryTrueResidualForestChordCutPieces
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestFullMarkPath (t : ForestShape) (i : ForestPosition t) : List (ForestPosition t) :=
  forestMarkAncestor t i 0 :: forestMarkSegment t i 0 (forestPosDepth t i)

omit [DecidableEq X] in
theorem forest_full_mark_path_length (t : ForestShape) (i : ForestPosition t) :
    (forestFullMarkPath t i).length=forestPosDepth t i+1 := by
  simp [forestFullMarkPath,forest_mark_segment_length]

theorem forest_full_mark_path_chain (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (i : ForestPosition t) :
    forestChartChain (forestPhysicalMarkedChart H G t) none (forestFullMarkPath t i) (some i) := by
  constructor
  · exact (forest_pos_parent_none_iff _ _).mpr (forest_mark_ancestor_first_is_root t i)
  · have h := forest_mark_segment_chain H G t i 0 (forestPosDepth t i) (by omega)
    rw [zero_add,forest_mark_ancestor_last] at h
    exact h

omit [DecidableEq X] in
theorem forest_full_mark_path_at (t : ForestShape) (i : ForestPosition t) (j : ℕ)
    (hj : j<(forestFullMarkPath t i).length) :
    (forestFullMarkPath t i)[j]?=some (forestMarkAncestor t i j) := by
  rw [forest_full_mark_path_length] at hj
  cases j with
  | zero => rfl
  | succ j =>
    rw [forestFullMarkPath,List.getElem?_cons_succ,forest_mark_segment_at _ _ _ _ _ (by omega),zero_add]

omit [DecidableEq X] in
theorem forest_full_mark_path_shape (t : ForestShape) (i : ForestPosition t) :
    (forestFullMarkPath t i).map (forestPosChildShape t)=forestMarkSteps t i := by
  apply List.ext_getElem?
  intro j
  have hl : ((forestFullMarkPath t i).map (forestPosChildShape t)).length=(forestMarkSteps t i).length := by
    rw [List.length_map,forest_full_mark_path_length,forest_mark_steps_length]
  by_cases hj : j<(forestMarkSteps t i).length
  · have hh : j<(forestFullMarkPath t i).length := by rwa [forest_full_mark_path_length,←forest_mark_steps_length]
    rw [List.getElem?_map,forest_full_mark_path_at t i j hh,forest_mark_step_child_shape t i j hj]
    rfl
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- A compressed root row is the original recipient's actual marginal,
even if the old root and a nonempty start of its route were integrated. -/
theorem forest_actual_traced_root_marginal (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (T : Finset (ForestPosition t)) (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (i : ForestPosition t) (hi : i∈T) (hp : C.parent i=none)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty) (y : X) :
    C.row i none y=forestMarkProb H G t none i y := by
  obtain ⟨_,_,hPath,hRow⟩ := hTrace.1 i hi
  rw [hp] at hPath
  have hl := forest_actual_trace_length H G t none (some i) (w i) hPath
  change forestPosDepth t i+1=0+(w i).length at hl
  have he : (w i).length=(forestFullMarkPath t i).length := by rw [forest_full_mark_path_length]; omega
  have hList := (forest_chart_chain_unique_from_end _ _ _ he _ _ _ hPath (forest_full_mark_path_chain H G t i)).2
  rw [hRow,hList,forest_actual_trace_raw_eval,forest_full_mark_path_shape]
  symm
  exact forest_mark_actual_path H G hH t none i y (by
    classical
    unfold forestAllowed
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,mem_filter.mpr ⟨hx,True.intro⟩⟩)

/-- Receiver marginals of every traced nonroot compressed row are the
two original actual mark marginals, so cutting internal edges and
resetting to the original recipient marginal preserves every marginal. -/
theorem forest_actual_traced_row_push_marginal (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (T : Finset (ForestPosition t)) (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (i j : ForestPosition t) (hi : i∈T) (hp : C.parent i=some j)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty) (y : X) :
    forestMarkProb H G t none i y =
      ∑ x∈H,forestMarkProb H G t none j x*C.row i (some x) y := by
  obtain ⟨_,hn,hPath,hRow⟩ := hTrace.1 i hi
  rw [hp] at hPath
  let A := forestPhysicalMarkedChart H G t
  let U := forestFullMarkPath t j
  let W := forestFullMarkPath t i
  have hLen : (U++w i).length=W.length := by
    have h := forest_actual_trace_length H G t (some j) (some i) (w i) hPath
    change forestPosDepth t i+1=forestPosDepth t j+1+(w i).length at h
    simp only [U,W,List.length_append,forest_full_mark_path_length]
    exact h.symm
  have hh := forest_chart_chain_append A none (some j) (some i) U (w i)
    (forest_full_mark_path_chain H G t j) hPath
  have hW := (forest_chart_chain_unique_from_end A (U++w i) W hLen _ _ _ hh
    (forest_full_mark_path_chain H G t i)).2
  have hE (a : ForestPosition t) (y : X) :
      forestMarkProb H G t none a y=forestChartPathRow A H (forestFullMarkPath t a) none y := by
    rw [forest_actual_trace_raw_eval,forest_full_mark_path_shape]
    exact forest_mark_actual_path H G hH t none a y (by
      classical
      unfold forestAllowed
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,mem_filter.mpr ⟨hx,True.intro⟩⟩)
  rw [hE,show forestFullMarkPath t i=W from rfl,←hW]
  rw [forest_chart_path_row_append A H U (w i) (by simp [U,forestFullMarkPath]) hn]
  exact sum_congr rfl (fun x hx=>by rw [hE,hRow])

section Generic
variable {V : Type*} [DecidableEq V]

def ForestMarkedChart.Marginals (C : ForestMarkedChart V X) (H : Finset X) (T : Finset V)
    (p : Option X) (μ : V→X→ℝ) : Prop :=
  ∀ i∈T,∀ y∈H,
    μ i y=(C.parent i).elim (C.row i p y) (fun j=>∑ x∈H,μ j x*C.row i (some x) y)

omit [DecidableEq X] in
def forestChartMarginalFuel (C : ForestMarkedChart V X) (H : Finset X) (p : Option X) :
    ℕ→V→X→ℝ
  | 0, _, _ => 0
  | n+1,i,y => (C.parent i).elim (C.row i p y)
      (fun j=>∑ x∈H,forestChartMarginalFuel C H p n j x*C.row i (some x) y)

omit [DecidableEq X] [DecidableEq V] in
theorem forest_chart_marginal_fuel_eq (C : ForestMarkedChart V X) (H : Finset X) (T : Finset V)
    (r : V→ℕ) (hC : C.Valid H T r) (p : Option X) (μ : V→X→ℝ)
    (h : C.Marginals H T p μ) (n : ℕ) (i : V) (y : X) (hi : i∈T) (hy : y∈H)
    (hn : r i<n) : forestChartMarginalFuel C H p n i y=μ i y := by
  induction n generalizing i y with
  | zero => omega
  | succ n ih =>
    rw [forestChartMarginalFuel,h i hi y hy]
    cases hp : C.parent i with
    | none => rfl
    | some j =>
      obtain ⟨hj,hr⟩ := hC.1 i hi j hp
      apply sum_congr rfl
      intro x hx
      rw [ih j x hj hx (by omega)]

omit [DecidableEq X] in
theorem forest_chart_cut_preserves_marginals (C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (p : Option X) (μ : V→X→ℝ) (h : C.Marginals H T p μ) :
    (C.cut J μ).Marginals H T p μ := by
  intro i hi y hy
  by_cases hJ : i∈J
  · simp [ForestMarkedChart.cut,hJ]
  · simpa only [ForestMarkedChart.cut,ite_eq_right hJ] using h i hi y hy

omit [DecidableEq X] in
theorem forest_chart_piece_inherits_marginals (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (r : V→ℕ) (a : V) (p : Option X) (μ : V→X→ℝ)
    (h : C.Marginals H T p μ) :
    C.Marginals H (forestChartPiece C T r a) p μ :=
  fun i hi y hy=>h i (mem_filter.mp hi).1 y hy

end Generic

/-- The exact root and all traced row pushes give the original marginal
field on *every* actual reduced piece after simultaneous cuts. -/
theorem forest_actual_cut_piece_marginals (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (T J : Finset (ForestPosition t)) (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (hne : H.Nonempty) (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty) (a : ForestPosition t) :
    let μ := fun i=>forestMarkProb H G t none i
    let B := C.cut J μ
    B.Marginals H (forestChartPiece B T (forestPosDepth t) a) none μ := by
  dsimp only
  apply forest_chart_piece_inherits_marginals
  apply forest_chart_cut_preserves_marginals
  intro i hi y hy
  cases h : C.parent i with
  | none =>
    exact (forest_actual_traced_root_marginal H G t T C w hTrace i hi h hne hH y).symm
  | some j =>
    exact forest_actual_traced_row_push_marginal H G t T C w hTrace i j hi h hne hH y

end
end JSP960.CriticalQuery.FixedSample


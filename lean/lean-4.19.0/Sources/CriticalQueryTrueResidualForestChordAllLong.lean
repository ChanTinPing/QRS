module

public import CriticalQueryTrueResidualForestChordCleaningBill
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*}

def forestChartAllLong (C : ForestMarkedChart V X) (T : Finset V)
    (w : V→List V) (L : ℕ) : Finset V :=
  T.filter (fun i=>(C.parent i).isSome ∧ L≤(w i).length)

theorem forest_chart_all_long_on (C : ForestMarkedChart V X) (T : Finset V)
    (w : V→List V) (L : ℕ) :
    ∀ i∈forestChartAllLong C T w L,i∈T ∧ (∃ p,C.parent i=some p) ∧ L≤(w i).length := by
  intro i hi
  obtain ⟨hT,hP,hL⟩:=mem_filter.mp hi
  refine ⟨hT,?_,hL⟩
  exact Option.isSome_iff_exists.mp hP

theorem forest_chart_all_long_off (C : ForestMarkedChart V X) (T : Finset V)
    (w : V→List V) (L : ℕ) :
    ∀ i∈T,i∉forestChartAllLong C T w L → ∀ p,C.parent i=some p → (w i).length≤L := by
  intro i hi hJ p hp
  by_contra! hh
  exact hJ (mem_filter.mpr ⟨hi,by simp [hp],hh.le⟩)

theorem forest_actual_all_long_physical_short (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (T : Finset (ForestPosition t)) (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t)) (L : ℕ) (μ : ForestPosition t→X→ℝ)
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w) :
    let B := C.cut (forestChartAllLong C T w L) μ
    ∀ i∈T,∀ j,B.parent i=some j → i∈forestStepBall (forestTemplateNeighbors t) j L := by
  classical
  dsimp only
  intro i hi j h
  by_cases hJ : i∈forestChartAllLong C T w L
  · simp [ForestMarkedChart.cut,hJ] at h
  · have hp : C.parent i=some j := by simpa [ForestMarkedChart.cut,hJ] using h
    have hPath := (hTrace.1 i hi).2.2.1
    rw [hp] at hPath
    exact forest_step_ball_mono _ _ _ _ (forest_chart_all_long_off C T w L i hi hJ j hp)
      (forest_actual_trace_in_ball H G t j i _ hPath)
end
end JSP960.CriticalQuery.FixedSample

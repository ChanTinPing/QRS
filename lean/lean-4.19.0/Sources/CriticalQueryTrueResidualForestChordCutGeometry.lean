module

public import CriticalQueryTrueResidualForestChordPieceGeometry
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

theorem forest_actual_cut_piece_ball (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (L : ℕ) (T J : Finset (ForestPosition t))
    (C : ForestMarkedChart (ForestPosition t) X)
    (μ : ForestPosition t→X→ℝ)
    (w : ForestPosition t→List (ForestPosition t))
    (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (hμ : ∀ i∈T, i∈J → ∑ x∈H,μ i x=1)
    (hCut : ∀ i∈T, i∉J → ∀ a,C.parent i=some a → (w i).length≤L)
    (a i j : ForestPosition t)
    (hi : i∈forestChartPiece (C.cut J μ) T (forestPosDepth t) a)
    (hj : j∈forestChartPiece (C.cut J μ) T (forestPosDepth t) a) :
    j∈forestStepBall (forestTemplateNeighbors t) i (2*T.card*L) := by
  apply forest_chart_piece_diameter_ball (C.cut J μ) H T (forestPosDepth t)
    (forest_chart_cut_valid C H T J μ _ hC hμ) _ _ L _ a i j hi hj
  · intro u v hv
    exact mem_filter.mpr ⟨mem_univ _,(forest_position_adj_symm t _ _).mp (mem_filter.mp hv).2⟩
  · intro v hv u hp
    change (if v∈J then none else C.parent v)=some u at hp
    by_cases hJ : v∈J
    · simp [hJ] at hp
    · rw [ite_eq_right hJ] at hp
      have hpath := (hTrace.1 v hv).2.2.1
      rw [hp] at hpath
      exact forest_step_ball_mono _ _ _ _ (hCut v hv hJ u hp) (forest_actual_trace_in_ball H G t u v _ hpath)

end
end JSP960.CriticalQuery.FixedSample

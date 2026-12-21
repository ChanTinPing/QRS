module

public import CriticalQueryTrueResidualForestChordPartitionError
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- Extract the purely finite representative encoding from the actual
cut chart of a witness. The bound is independent of how the stronger
parent markers were chosen. -/
theorem forest_actual_witness_representative (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (F : Finset (ForestPosition t×ForestPosition t)) (m : ℕ) (hm : F.card=m)
    (T : Finset (ForestPosition t)) (C : ForestMarkedChart (ForestPosition t) X)
    (w : ForestPosition t→List (ForestPosition t)) (L R : ℕ)
    (μ : ForestPosition t→X→ℝ) (hC : C.Valid H T (forestPosDepth t))
    (hTrace : (forestPhysicalMarkedChart H G t).Traces C H T w)
    (hμ : ∀ i∈T,i∈forestChartAllLong C T w L → ∑ x∈H,μ i x=1)
    (hMark : forestChordParentSet t F⊆T) (hR : 2*T.card*L≤R) :
    let key := forestChartRoot (C.cut (forestChartAllLong C T w L) μ) (forestPosDepth t)
    let f := forestChordWitnessSlots m F hm
    ∃ r : (Fin m×Bool)→Fin m×Bool,
      ((univ : Finset (Fin m×Bool)).image r).card=(forestChordActiveRoots F key).card ∧
      ∀ i,f i∈forestStepBall (forestTemplateNeighbors t) (f (r i)) R := by
  classical
  dsimp only
  let Z := forestChartAllLong C T w L
  let B := C.cut Z μ
  let key := forestChartRoot B (forestPosDepth t)
  let f := forestChordWitnessSlots m F hm
  obtain ⟨r,hRkey,hRcard⟩:=forest_chord_representative_map (key ∘ f)
  rw [←forest_chord_active_roots_eq_slots_image m F hm key] at hRcard
  refine ⟨r,hRcard,?_⟩
  intro i
  have hi : f i∈T := hMark (mem_union_left _
    ((forest_chord_witness_slots_endpoint m F hm (f i)).mpr ⟨i,rfl⟩))
  have hj : f (r i)∈T := hMark (mem_union_left _
    ((forest_chord_witness_slots_endpoint m F hm (f (r i))).mpr ⟨r i,rfl⟩))
  have hJ : f (r i)∈forestChartPiece B T (forestPosDepth t) (key (f i)) :=
    mem_filter.mpr ⟨hj,hRkey i⟩
  have hI : f i∈forestChartPiece B T (forestPosDepth t) (key (f i)) :=
    mem_filter.mpr ⟨hi,rfl⟩
  have hB := forest_chart_cut_valid C H T Z μ (forestPosDepth t) hC hμ
  have hSym : ∀ a b : ForestPosition t,b∈forestTemplateNeighbors t a → a∈forestTemplateNeighbors t b :=
    fun a b hh=>mem_filter.mpr ⟨mem_univ _,(forest_position_adj_symm t a b).mp (mem_filter.mp hh).2⟩
  have hShort : ∀ i∈T,∀ j,B.parent i=some j →
      i∈forestStepBall (forestTemplateNeighbors t) j L := by
    intro i hi j h
    by_cases hJ : i∈Z
    · simp [B,ForestMarkedChart.cut,hJ] at h
    · have hp : C.parent i=some j := by simpa [B,ForestMarkedChart.cut,hJ] using h
      have hPath := (hTrace.1 i hi).2.2.1
      rw [hp] at hPath
      exact forest_step_ball_mono _ _ _ _ (forest_chart_all_long_off C T w L i hi hJ j hp)
        (forest_actual_trace_in_ball H G t j i _ hPath)
  exact forest_step_ball_mono _ _ _ _ hR
    (forest_chart_piece_diameter_ball B H T (forestPosDepth t) hB _ hSym L hShort _ _ _ hJ hI)
end
end JSP960.CriticalQuery.FixedSample

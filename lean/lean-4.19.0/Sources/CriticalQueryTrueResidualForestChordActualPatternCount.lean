module

public import CriticalQueryTrueResidualForestChordPieceRepCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I]

/-- The cut chart may depend on the entire witness assignment. Only the
fixed finite pattern of which slots belong to a representative piece
is used in counting. -/
theorem forest_count_physical_cut_pattern (H : Finset X) (G : SimpleGraph X)
    (c : ForestShape) (b L K : ℕ) (hc : c.maxWidth≤b)
    (S : Finset I) (r : I→I) (hr : ∀ j∉S,r j∈S)
    (W : Finset (I→ForestPosition (ForestTop c)))
    (hChart : ∀ f∈W, ∃ T J : Finset (ForestPosition (ForestTop c)),
     ∃ C : ForestMarkedChart (ForestPosition (ForestTop c)) X,
     ∃ μ : ForestPosition (ForestTop c)→X→ℝ,
     ∃ w : ForestPosition (ForestTop c)→List (ForestPosition (ForestTop c)),
      C.Valid H T (forestPosDepth (ForestTop c)) ∧
      (forestPhysicalMarkedChart H G (ForestTop c)).Traces C H T w ∧
      (∀ i∈T,i∈J → ∑ x∈H,μ i x=1) ∧
      (∀ i∈T,i∉J → ∀ a,C.parent i=some a → (w i).length≤L) ∧ T.card≤K ∧
      ∀ j∉S,∃ a,
        f (r j)∈forestChartPiece (C.cut J μ) T (forestPosDepth (ForestTop c)) a ∧
        f j∈forestChartPiece (C.cut J μ) T (forestPosDepth (ForestTop c)) a) :
    W.card ≤ Fintype.card (ForestPosition (ForestTop c))^S.card *
      ((b+2)^(2*K*L))^(Fintype.card I-S.card) := by
  classical
  let A := forestTemplateNeighbors (ForestTop c)
  have hBound := forest_count_piece_representatives A (2*K*L) ((b+2)^(2*K*L))
    (fun x=>forest_top_ball_card c x b _ hc) S r hr
  refine (card_le_card (show W⊆({f : I→ForestPosition (ForestTop c) | ∀ j∉S,
    f j∈forestStepBall A (f (r j)) (2*K*L)} : Finset _) from ?_)).trans hBound
  intro f hf
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro j hj
  obtain ⟨T,J,C,μ,w,hC,hTrace,hμ,hCut,hK,hPiece⟩:=hChart f hf
  obtain ⟨a,h1,h2⟩:=hPiece j hj
  exact forest_step_ball_mono A _ _ _ (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 hK))
    (forest_actual_cut_piece_ball H G (ForestTop c) L T J C μ w hC hTrace hμ hCut a
      (f (r j)) (f j) h1 h2)
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryTrueResidualForestChordCutGeometry
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V X : Type*}

private theorem first_ball (A : V→Finset V) (b z : V) (hz : z∈A b) :
    z∈forestStepBall A b 1 := by
  classical
  exact Finset.mem_biUnion.mpr ⟨b,mem_singleton_self _,mem_insert_of_mem hz⟩

variable [DecidableEq V]

/-- Adding the neighboring witness z to a chart cannot place z in the
piece of a different well-separated old mark i. No consistency of
the compressed charts before and after adding z is required. -/
theorem forest_piece_neighbor_avoids_separated_mark
    (C : ForestMarkedChart V X) (H : Finset X) (T : Finset V)
    (r : V→ℕ) (hC : C.Valid H T r) (A : V→Finset V)
    (hA : ∀ a b,b∈A a → a∈A b) (L R : ℕ)
    (hShort : ∀ i∈T,∀ j,C.parent i=some j → i∈forestStepBall A j L)
    (hR : 1+2*T.card*L≤R) (a b i z : V)
    (hz : z∈A b) (hfar : i∉ forestStepBall A b R)
    (hi : i∈forestChartPiece C T r a) :
    z∉forestChartPiece C T r a := by
  classical
  intro hz'
  have hs := forest_chart_piece_diameter_ball C H T r hC A hA L hShort a z i hz' hi
  have ho := first_ball A b z hz
  exact hfar (forest_step_ball_mono A b _ _ hR
    (forest_step_ball_compose A b z i 1 _ ho hs))

end
end JSP960.CriticalQuery.FixedSample

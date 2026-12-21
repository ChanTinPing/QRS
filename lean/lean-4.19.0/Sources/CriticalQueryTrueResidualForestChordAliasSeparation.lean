module

public import CriticalQueryTrueResidualForestChordContamination
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

/-- Strong leading spacing survives replacing the unused endpoint b
by an arbitrary physical neighbor z. The enlarged marked-chart
partition need not agree with the earlier partition. -/
theorem forest_contamination_targets_separate
    (C : ForestMarkedChart V X) (H : Finset X) (T : Finset V)
    (r : V→ℕ) (hC : C.Valid H T r) (A : V→Finset V)
    (hA : ∀ a b,b∈A a → a∈A b) (L R : ℕ)
    (hShort : ∀ i∈T,∀ j,C.parent i=some j → i∈forestStepBall A j L)
    (hR : 1+2*T.card*L≤R) (M : Finset V) (b z : V) (hb : b∈M) (hz : z∈A b)
    (hFar : ∀ i∈M,∀ j∈M,i≠j → j∉forestStepBall A i R)
    (u v : V) (hu : u∈insert z (M.erase b)) (hv : v∈insert z (M.erase b))
    (huv : u≠v) (huT : u∈T) (hvT : v∈T) :
    forestChartRoot C r u≠forestChartRoot C r v := by
  classical
  intro hSame
  let a := forestChartRoot C r u
  have hU : u∈forestChartPiece C T r a := mem_filter.mpr ⟨huT,rfl⟩
  have hV : v∈forestChartPiece C T r a := mem_filter.mpr ⟨hvT,hSame.symm⟩
  by_cases hUZ : u=z
  · have hvZ : v≠z := fun hVZ=>huv (hUZ.trans hVZ.symm)
    obtain ⟨hvB,hvM⟩:=mem_erase.mp ((mem_insert.mp hv).resolve_left hvZ)
    exact forest_piece_neighbor_avoids_separated_mark C H T r hC A hA L R hShort hR
      a b v z hz (hFar b hb v hvM hvB.symm) hV (hUZ ▸ hU)
  · obtain ⟨huB,huM⟩:=mem_erase.mp ((mem_insert.mp hu).resolve_left hUZ)
    by_cases hVZ : v=z
    · exact forest_piece_neighbor_avoids_separated_mark C H T r hC A hA L R hShort hR
        a b u z hz (hFar b hb u huM huB.symm) hU (hVZ ▸ hV)
    · obtain ⟨_,hvM⟩:=mem_erase.mp ((mem_insert.mp hv).resolve_left hVZ)
      exact hFar u huM v hvM huv
        (forest_step_ball_mono A _ _ _ (by omega)
          (forest_chart_piece_diameter_ball C H T r hC A hA L hShort a u v hU hV))
end
end JSP960.CriticalQuery.FixedSample

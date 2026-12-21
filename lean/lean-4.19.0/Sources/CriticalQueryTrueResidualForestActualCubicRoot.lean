module

public import CriticalQueryTrueResidualForestActualRootSizes
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

omit [DecidableEq V] in
theorem forest_component_vertices_injective (G : SimpleGraph V) :
    Function.Injective (forestComponentVertices (G:=G)) := by
  intro c d h
  apply ConnectedComponent.supp_injective
  ext v
  have hh := congrArg (fun t : Finset V=>v∈t) h
  simpa [forestComponentVertices] using hh

theorem forest_component_fiber_part (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (univ.filter (fun v=>forestComponentVertices (G.connectedComponentMk v)=forestComponentVertices c)) =
      forestComponentVertices c := by
  ext v
  simp only [forestComponentVertices,mem_filter,mem_univ,true_and,ConnectedComponent.mem_supp_iff]
  exact (forest_component_vertices_injective G).eq_iff

theorem forest_actual_cubic_mass_root_sq (a b : E→V) (S : Finset E) :
    forestActualCubicMass a b S =
      ∑ v : V,((forestComponentVertices ((forestGraphicGraph a b S).connectedComponentMk v)).card:ℝ)^2 := by
  classical
  let G := forestGraphicGraph a b S
  let comp := fun v=>forestComponentVertices (G.connectedComponentMk v)
  have hg (C : Finset V) :
      ((univ.filter (fun v=>comp v=C)).card:ℝ)=forestActualComponentSize a b S C := by
    unfold forestActualComponentSize
    split_ifs with hC
    · obtain ⟨c,rfl⟩:=hC
      rw [forest_component_fiber_part G c]
    · have hz : (univ.filter (fun v=>comp v=C))=∅ := by
        ext v
        simp only [mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
        exact fun hv=>hC ⟨G.connectedComponentMk v,hv⟩
      rw [hz,card_empty,Nat.cast_zero]
  have h := forest_component_cubes_eq_root_square comp
  change (∑ C,((univ.filter (fun v=>comp v=C)).card:ℝ)^3)=
    ∑ v,((univ.filter (fun v'=>comp v'=comp v)).card:ℝ)^2 at h
  simp_rw [hg] at h
  unfold forestActualCubicMass
  rw [h]
  apply sum_congr rfl
  intro v _
  have hC : forestActualComponent a b S (comp v) := ⟨G.connectedComponentMk v,rfl⟩
  simp [forestActualComponentSize,hC,comp,G]

omit [Fintype X] in
theorem forest_actual_cubic_mass_sample_root_sq (a b : E→V) (S : Finset E)
    (G : SimpleGraph X) (f : V→X) (hInj : Function.Injective f)
    (hGraph : forestGraphicGraph a b S=G.comap f) :
    forestActualCubicMass a b S=
      ∑ x∈(univ.image f),((rootedSampleComponent G (univ.image f) x).card:ℝ)^2 := by
  rw [forest_actual_cubic_mass_root_sq a b S]
  rw [hGraph]
  simp_rw [forest_label_root_size G f hInj]
  rw [sum_image (fun _ _ _ _ h=>hInj h)]

end
end JSP960.CriticalQuery.Predictable


module

public import CriticalQueryTrueResidualForestChordPhysicalGuard
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {I V X : Type*} [DecidableEq V]

/-- Integrating any collection of disjoint internal connector blocks
separates over the block factors, even when several factors depend
on the same pinned endpoint labels outside those blocks. -/
theorem forest_integrate_many_connector_blocks (H : Finset X)
    (L : I→List V) (W : I→(V→X)→ℝ) (R : (V→X)→ℝ) (J : List I)
    (hDis : J.Pairwise (fun i j=>List.Disjoint (L i) (L j)))
    (hW : ∀ i∈J,∀ j∈J,i≠j → ∀ v∈L j,∀ f z,
      W i (Function.update f v z)=W i f)
    (hNe : J.Nodup)
    (hR : ∀ i∈J,∀ v∈L i,∀ f z,R (Function.update f v z)=R f)
    (f : V→X) :
    forestChartIntegrate H (J.flatMap L) (fun g=>R g*(J.map (fun i=>W i g)).prod) f =
      R f*(J.map (fun i=>forestChartIntegrate H (L i) (W i) f)).prod := by
  induction J with
  | nil => simp [forestChartIntegrate]
  | cons i J ih =>
    obtain ⟨hNot,hNd⟩:=List.nodup_cons.mp hNe
    obtain ⟨hSide,hD⟩:=List.pairwise_cons.mp hDis
    have hIJ (j : I) (hj : j∈J) : i≠j := fun h=>hNot (h ▸ hj)
    have hOff (v : V) (hv : v∈L i) (g : V→X) (z : X) :
        R (Function.update g v z)*(J.map (fun j=>W j (Function.update g v z))).prod =
        R g*(J.map (fun j=>W j g)).prod := by
      rw [hR i List.mem_cons_self v hv]
      congr 2
      apply List.map_congr_left
      intro j hj
      exact hW j (List.mem_cons_of_mem _ hj) i List.mem_cons_self (hIJ j hj).symm v hv g z
    simp only [List.flatMap_cons,List.map_cons,List.prod_cons]
    rw [forest_chart_integrate_append]
    have he : (fun g=>R g*(W i g*(J.map (fun j=>W j g)).prod)) =
        (fun g=>W i g*(R g*(J.map (fun j=>W j g)).prod)) := by
      funext g
      exact mul_left_comm _ _ _
    rw [he]
    have hE : forestChartIntegrate H (L i)
        (fun g=>W i g*(R g*(J.map (fun j=>W j g)).prod)) =
        (fun g=>(R g*(J.map (fun j=>W j g)).prod)*forestChartIntegrate H (L i) (W i) g) := by
      funext g
      rw [forest_chart_integrate_mul_right H (L i) (W i)
        (fun k=>R k*(J.map (fun j=>W j k)).prod) hOff,mul_comm]
    rw [hE]
    rw [forest_chart_integrate_mul_right H]
    · rw [ih hD (fun j hj k hk h=>hW j (List.mem_cons_of_mem _ hj) k
        (List.mem_cons_of_mem _ hk) h) hNd (fun j hj=>hR j (List.mem_cons_of_mem _ hj))]
      ring
    · intro v hv g z
      obtain ⟨j,hj,hv⟩:=List.mem_flatMap.mp hv
      exact forest_chart_integrate_update_off H (L i) (W i) v
        (fun h=>hSide j hj h hv) g z (hW i List.mem_cons_self j
        (List.mem_cons_of_mem _ hj) (hIJ j hj) v hv)
end
end JSP960.CriticalQuery.FixedSample

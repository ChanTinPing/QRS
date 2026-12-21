module

public import CriticalQueryTrueResidualForestChordTwoPieceMarginal
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type*} [DecidableEq V]

/-- Integrals factor across disjoint blocks closed under actual chart
parents. A block may itself consist of two full cut pieces. -/
theorem forest_chart_closed_block_product (C : ForestMarkedChart V X)
    (H : Finset X) (p : Option X) (J : List I) (hJn : J.Nodup)
    (S : I→Finset V) (Q : I→(V→X)→ℝ)
    (hDis : ∀ i∈J,∀ j∈J,i≠j → Disjoint (S i) (S j))
    (hClosed : ∀ i∈J,∀ v∈S i,∀ a,C.parent v=some a → a∈S i)
    (hTest : ∀ i∈J,∀ f g,(∀ v∈S i,f v=g v) → Q i f=Q i g)
    (f : V→X) :
    forestChartIntegrate H (J.flatMap (fun i=>(S i).toList))
      (fun g=>(J.map (fun i=>forestChartWeighted C (S i) p (Q i) g)).prod) f =
      (J.map (fun i=>forestChartIntegrate H (S i).toList (forestChartWeighted C (S i) p (Q i)) f)).prod := by
  let L := fun i=>(S i).toList
  let W := fun i=>forestChartWeighted C (S i) p (Q i)
  have hLists : J.Pairwise (fun i j=>List.Disjoint (L i) (L j)) :=
    (List.Pairwise.and_mem.mp hJn).imp (fun {i j} h v hi hj=>disjoint_left.mp
      (hDis i h.1 j h.2.1 h.2.2) (by simpa [L] using hi) (by simpa [L] using hj))
  have hOff : ∀ i∈J,∀ j∈J,i≠j → ∀ v∈L j,∀ g z,W i (Function.update g v z)=W i g := by
    intro i hi j hj hij v hv g z
    have hvj : v∈S j := by simpa [L] using hv
    have hvNo : v∉S i := fun hv'=>disjoint_left.mp (hDis i hi j hj hij) hv' hvj
    have hne (w : V) (hw : w∈S i) : w≠v := fun he=>hvNo (he ▸ hw)
    unfold W forestChartWeighted
    rw [hTest i hi _ _ (fun w hw=>Function.update_of_ne (hne w hw) _ _)]
    congr 1
    apply prod_congr rfl
    intro w hw
    exact forest_chart_factor_update_off C p g w v z (hne w hw)
      (fun h=>hvNo (hClosed i hi w hw v h))
  simpa only [one_mul] using forest_integrate_many_connector_blocks H L W
    (fun _=>1) J hLists hOff hJn (fun _ _ _ _ _ _=>rfl) f
end
end JSP960.CriticalQuery.FixedSample

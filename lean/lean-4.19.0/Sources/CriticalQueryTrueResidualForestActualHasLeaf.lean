module

public import CriticalQueryTrueResidualForestActualCommonExteriorClip
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Every nonempty finite forest has a vertex with at most one neighbor.
The restriction to a genuine component, not an arbitrary induced set,
is what transfers its small degree back to the whole graph. -/
theorem forest_finite_has_leaf [Nonempty V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ v : V,∀ x y,G.Adj v x→G.Adj v y→x=y := by
  classical
  let root : V := Classical.choice inferInstance
  let C := G.connectedComponentMk root
  let H := G.induce C.supp
  let φ : H →g G := ⟨Subtype.val,fun h=>h⟩
  have hT : H.IsTree := ⟨C.connected_toSimpleGraph,fun _ w cyc=>hG (w.map φ) (cyc.map Subtype.val_injective)⟩
  have hD : ∃ v : C.supp,H.degree v≤1 := by
    by_contra! h
    have hn : (2:ℕ)*Fintype.card (↥C.supp)≤∑ v,H.degree v := by
      calc
        2*Fintype.card (↥C.supp) = ∑ _ : C.supp,(2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun v _=>h v)
    rw [H.sum_degrees_eq_twice_card_edges] at hn
    have ht := hT.card_edgeFinset
    omega
  obtain ⟨v,hv⟩:=hD
  refine ⟨v.val,fun x y hx hy=>?_⟩
  let x' : C.supp := ⟨x,(C.mem_supp_congr_adj hx).mp v.property⟩
  let y' : C.supp := ⟨y,(C.mem_supp_congr_adj hy).mp v.property⟩
  by_contra hn
  have hN : x'≠y' := fun he=>hn (congrArg Subtype.val he)
  have hx' : x'∈H.neighborFinset v := (mem_neighborFinset H v x').mpr hx
  have hy' : y'∈H.neighborFinset v := (mem_neighborFinset H v y').mpr hy
  have hCard := card_le_card (show ({x',y'} : Finset (↥C.supp))⊆H.neighborFinset v by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx'
    · exact hy')
  rw [card_insert_of_notMem (by simpa using hN),card_singleton,card_neighborFinset_eq_degree] at hCard
  omega

end
end JSP960.CriticalQuery.Predictable


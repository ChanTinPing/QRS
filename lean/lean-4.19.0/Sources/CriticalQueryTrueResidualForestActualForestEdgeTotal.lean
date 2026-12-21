module

public import CriticalQueryTrueResidualForestActualChordTotalRate
public import CriticalQueryTrueResidualForestActualEditShapeWidth
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V]

theorem forest_graphic_card_le_vertices (a b : E→V)
    (hI : Function.Injective (fun i=>s(a i,b i))) (hNe : ∀ i,a i≠b i)
    (S : Finset E) (hF : forestGraphicFeasible a b S) : S.card≤Fintype.card V := by
  classical
  let G := forestGraphicGraph a b S
  obtain ⟨t,e,he⟩:=forest_acyclic_exists_shape G hF
  have h := forest_adj_count G
  rw [forest_graphic_edgefinset_card a b hI hNe] at h
  have hC : (∑ i : V,∑ j : V,if G.Adj i j then (1:ℕ) else 0) =
      ∑ i : ForestPosition t,∑ j : ForestPosition t,if forestPosAdj t i j then 1 else 0 := by
    rw [←e.sum_comp (fun i=>∑ j : V,if G.Adj i j then (1:ℕ) else 0)]
    apply sum_congr rfl
    intro i _
    rw [←e.sum_comp (fun j=>if G.Adj (e i) j then (1:ℕ) else 0)]
    exact sum_congr rfl (fun j _=>if_congr (he i j).symm rfl rfl)
  rw [hC,forest_adj_pos_card] at h
  have hv : t.mass=Fintype.card V := (forest_position_card t).symm.trans (Fintype.card_congr e)
  have hd : t.edges≤t.mass := Nat.sub_le _ _
  omega

end
end JSP960.CriticalQuery.Predictable


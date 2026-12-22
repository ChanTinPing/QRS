module

public import CriticalQueryTrueResidualForestHeatBathComponent
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def forestComponentVertices {G : SimpleGraph V} (c : G.ConnectedComponent) : Finset V :=
  univ.filter (·∈c.supp)

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem forest_graphic_occupied_component_count
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ i,a i≠b i) (S : Finset E) (hF : forestGraphicFeasible a b S)
    (c : (forestGraphicGraph a b S).ConnectedComponent) :
    (S.filter (fun e=>a e∈c.supp ∨ b e∈c.supp)).card≤(forestComponentVertices c).card := by
  classical
  let G := forestGraphicGraph a b S
  let H := G.induce c.supp
  let B := S.filter (fun e=>a e∈c.supp ∨ b e∈c.supp)
  have hF' : G.IsAcyclic := hF
  let φ : H →g G := ⟨Subtype.val,fun h=>h⟩
  have hT : H.IsTree := ⟨c.connected_toSimpleGraph,fun _ w cyc=>
    hF' (w.map φ) (cyc.map Subtype.val_injective)⟩
  have adj (e : ↥B) : G.Adj (a e.val) (b e.val) := by
    unfold G forestGraphicGraph
    rw [fromEdgeSet_adj]
    exact ⟨⟨e.val,(mem_filter.mp e.property).1,rfl⟩,hNe _⟩
  have am (e : ↥B) : a e.val∈c.supp := by
    rcases (mem_filter.mp e.property).2 with ha|hb
    · exact ha
    · exact (c.mem_supp_congr_adj (adj e)).mpr hb
  have bm (e : ↥B) : b e.val∈c.supp := (c.mem_supp_congr_adj (adj e)).mp (am e)
  let aa (e : ↥B) : c.supp := ⟨a e.val,am e⟩
  let bb (e : ↥B) : c.supp := ⟨b e.val,bm e⟩
  let ψ (e : ↥B) : H.edgeSet :=
    ⟨s(aa e,bb e),by exact adj e⟩
  have hψ : Function.Injective ψ := by
    intro e j he
    apply Subtype.ext
    apply hI
    exact congrArg (fun z : H.edgeSet=>Sym2.map Subtype.val z.val) he
  have hCard := Fintype.card_le_of_injective ψ hψ
  rw [Fintype.card_coe,←edgeFinset_card] at hCard
  have he : Fintype.card (↥c.supp)= (forestComponentVertices c).card := by
    rw [←Fintype.card_coe (s:=forestComponentVertices c)]
    exact Fintype.card_congr {
      toFun := fun x=>⟨x.val,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩
      invFun := fun x=>⟨x.val,(mem_filter.mp x.property).2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  have ht := hT.card_edgeFinset
  rw [he] at ht
  exact hCard.trans (by omega)

end
end JSP960.CriticalQuery.Predictable


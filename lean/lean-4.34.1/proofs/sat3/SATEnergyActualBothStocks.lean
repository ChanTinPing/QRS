module

public import SATEnergyRightReservoir
@[expose] public section

/-! The actual two-sided matching reservoirs of each ordinary good tape. -/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

theorem actualGoodTape_both_stocks {α : ℝ} (F : PaperFactory α) (t : ℕ)
    (W : Garden.Window.Natural F.sampler t) (w : FactoryPhysical F t)
    (hw : actualBandTape F t w.1) (s : Bool × F.A) :
    w.2.val.stock s≤t^300 := by
  let _ := Garden.sample_graph (b:=F.u*3) t
  let l := book (n:=t^400) F.sampler.left
  let r := book (n:=t^400) F.sampler.right
  let H := physicalBaseGraph l r (h:=t^300) w
  have hv : exhibit H = Bipartite.visible (l w.1.1) (r w.1.1) w.2.val :=
    factoryPhysical_fitted F t w (actualBand_fit F t W w.1 hw)
  rcases s with ⟨side,a⟩
  cases side
  · exact left_stock_le_open_holes (l w.1.1) (r w.1.1) w.2.val H hv a
  · exact right_stock_le_open_holes (l w.1.1) (r w.1.1) w.2.val H hv a

#print axioms actualGoodTape_both_stocks
end Response.SATModel.EnergyBridge

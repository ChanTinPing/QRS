module

public import SATEnergyFixedWindowReturnR
public import SATEnergyFixedWindowStarSum
public import SATEnergyClauseAccount
public import SATEnergyPointBoth
public import SATReverseVertexEstimate
@[expose] public section

/-! Actual planted-factory realization.  The graph exists for every tolerance
and finite family of positive-degree test profiles before the report bound is
chosen.  In particular, the price uses exactly the sampler of the repair and
profile statements, not a separately optimized finite channel. -/
noncomputable section
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge.WindowTrace EnergyBridge.WindowTrace.FixedBank.Palm

theorem vertexEstimate_actual : VertexEstimate :=
  Budget.close (@var_account) (@clause_account) star_both

theorem priceOffer_actual : Redraw.PriceOffer newDraw :=
  Budget.quote_actual (@var_account) (@clause_account) star_both

theorem realization_actual : Boundary.Realization 0 :=
  realization_of_price priceOffer_actual

#print axioms vertexEstimate_actual
#print axioms priceOffer_actual
#print axioms realization_actual
end Response.SATModel.ReverseReport.Cavity

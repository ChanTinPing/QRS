module

public import SATEnergyFittedBayes
public import SATEnergyPairLSC
public import SATEnergyCloseScore
@[expose] public section

/-! Pass to a single compact report law for both sides of the actual
finite word experiment.  All the finite cutoff costs use the same sample. -/
noncomputable section
open scoped Classical Topology
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport ReverseReport.Cavity
theorem fitted_passage {d : ℕ} (e : LiteralEdgeReport d ↪ ℕ) : Passage e :=
  passage_of_read_pair (fun _ _ _ hk hr => fitted_bayes hk hr) (fun _ _ _ hk hr => pair_lsc hk hr)

theorem fitted_price_of_countable
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, FixedPrice d ε) : Redraw.PriceOffer newDraw := by
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε)] with d hd
  exact fun e => compact_price e hε hd (fitted_passage e)

theorem fitted_price (hs : SingleSide) (hp : Products) (hv : VertexEstimate) :
    Redraw.PriceOffer newDraw :=
  fitted_price_of_countable (fixed_score hs hp hv)

#print axioms fitted_passage
#print axioms fitted_price
end Response.SATModel.EnergyBridge.WindowTrace

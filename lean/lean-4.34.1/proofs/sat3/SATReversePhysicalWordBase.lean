module

public import SATEnergyCountableFee
public import SATReversePositiveWordDensity
@[expose] public section

/-! Density of one hidden word on all sockets other than the entrance. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.BayesProof

def density {d n : ℕ} (Γ : SignedReports d) (side : Bool) (signs : Fin n → Bool)
    (i : Fin n) (u : OtherSlots i → CompactPosterior (SignedLiteralEdgeReport d))
    (w : Fin n → SignedLiteralEdgeReport d) : ℝ≥0∞ :=
  wordRate d side ⟨n,signs⟩ w * ENNReal.ofReal (∏ k : OtherSlots i,
    posteriorWordSlotLikelihood (fun _ => Γ (!side)) (fun t : OtherSlots i => w t.val) k (u k))

end Response.SATModel.ReverseReport.BayesProof

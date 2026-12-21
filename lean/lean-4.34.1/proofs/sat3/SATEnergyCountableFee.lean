module

public import SATEnergyCountableFixed
@[expose] public section

/-! XXIV (2), normalized per original variable.  The native word laws are
intensities: total variable mass one, total clause mass α, socket mass 3α.
The public partition is exactly the one used by CountableFixed. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {d : ℕ}
abbrev PublicType := Σ n : ℕ, Fin n → Bool

def wordRate (d : ℕ) (side : Bool) (t : PublicType)
    (w : Fin t.1 → SignedLiteralEdgeReport d) : ℝ≥0∞ :=
  if publicSigns side ⟨t.1,w⟩ = t.2 then
    (nativeLiteralWordSides d).law side {⟨t.1,w⟩}
  else 0

def typeRate (d : ℕ) (side : Bool) (t : PublicType) : ℝ≥0∞ :=
  ∑' w, wordRate d side t w

def edgeRatio (j : SignedLiteralEdgeReport d) (q : CompactPosterior (SignedLiteralEdgeReport d)) :
    ℝ≥0∞ := (compactPosteriorCoeff j q : ℝ≥0∞) / signedActualEdgeLaw d {j}

def starZ (side : Bool) (t : PublicType)
    (q : Fin t.1 → CompactPosterior (SignedLiteralEdgeReport d)) : ℝ≥0∞ :=
  (∑' w, wordRate d side t w * ∏ i, edgeRatio (w i) (q i)) / typeRate d side t

def edgeZ (q r : CompactPosterior (SignedLiteralEdgeReport d)) : ℝ≥0∞ :=
  ∑' j, edgeRatio j q * (compactPosteriorCoeff j r : ℝ≥0∞)

def logCharge (x : ℝ≥0∞) : ℝ := x.toReal * Real.log x.toReal

def starCharge (Γ : SignedReports d) (side : Bool) (t : PublicType) : ℝ :=
  (typeRate d side t).toReal *
    ∫ q, logCharge (starZ side t q) ∂Measure.pi
      (fun _ : Fin t.1 => (Γ (!side) : Measure (CompactPosterior (SignedLiteralEdgeReport d))))

def pairCharge (Γ : SignedReports d) : ℝ :=
  ∫ q, logCharge (edgeZ q.1 q.2) ∂(Γ false : Measure (CompactPosterior (SignedLiteralEdgeReport d))).prod
    (Γ true : Measure (CompactPosterior (SignedLiteralEdgeReport d)))

def countableFee (Γ : SignedReports d) : ℝ :=
  (∑ side, ∑' t, starCharge Γ side t) - 3 * Boundary.density * pairCharge Γ

#print axioms countableFee
end Response.SATModel.ReverseReport

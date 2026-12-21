module

public import SATEnergyCountableFee
@[expose] public section
/-! A marked output also has to be a posterior given the *observations*;
the fixed point law alone would only calibrate it against its own value. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def PortBayes {d : ℕ} (Γ : SignedReports d) (side : Bool) (f : PortReader d) : Prop :=
  ∀ (n : ℕ) (signs : Fin n → Bool) (i : Fin n) (j : SignedLiteralEdgeReport d)
      {T : Set (OtherSlots i → CompactPosterior (SignedLiteralEdgeReport d))}, MeasurableSet T →
    (∑' w : Fin n → SignedLiteralEdgeReport d, wordRate d side ⟨n,signs⟩ w *
      ∫⁻ u in T, (compactPosteriorCoeff j (f n signs i u) : ℝ≥0∞)
        ∂tiltedInputs Γ side ⟨⟨n,w⟩,i⟩) =
    ∑' w : Fin n → SignedLiteralEdgeReport d, wordRate d side ⟨n,signs⟩ w *
      (if w i = j then tiltedInputs Γ side ⟨⟨n,w⟩,i⟩ T else 0)

structure CountableBayes (d : ℕ) (Γ : SignedReports d) : Prop where
  bary : ∀ s j, posteriorBarycentre (Γ s : Measure _) j = signedActualEdgeLaw d {j}
  read : ∀ side : Bool, ∃ f : PortReader d,
    (∀ n signs i, Measurable (f n signs i)) ∧
    (∀ j, signedActualEdgeLaw d {j} ≠ 0 →
      posteriorPortTilt (Γ side : Measure _) j =
        Measure.sum fun p : AtWordPort (SignedLiteralEdgeReport d) =>
          markContinuation ((nativeLiteralWordSides d).law side) j {p} •
            (tiltedInputs Γ side p).map (f p.1.1 (publicSigns side p.1) p.2)) ∧
    PortBayes Γ side f

theorem CountableBayes.fixed {d : ℕ} {Γ : SignedReports d} (h : CountableBayes d Γ) :
    CountableFixed d Γ := by
  refine ⟨h.bary,fun side => ?_⟩
  obtain ⟨f,hf,hread,_⟩ := h.read side
  exact ⟨f,hf,hread⟩

#print axioms CountableBayes.fixed
end Response.SATModel.ReverseReport

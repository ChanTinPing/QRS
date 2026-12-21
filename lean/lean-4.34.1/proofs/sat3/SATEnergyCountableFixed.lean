module

public import SATReverseActualNativeSignedPalm
public import SATEnergyWordPortContinuation
public import SATReverseCountablePosteriorPortTilt
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
@[expose] public section

/-! The XXV observation alphabet, fixed depth, in the generative direction.
The sign lives on the variable slot. A clause sees none of its hidden word
except messages delivered by its other incident edges. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev SignedReports (d : ℕ) :=
  Bool → ProbabilityMeasure (CompactPosterior (SignedLiteralEdgeReport d))

abbrev OtherSlots {n : ℕ} (i : Fin n) := {k : Fin n // k ≠ i}

abbrev PortReader (d : ℕ) :=
  ∀ n : ℕ, (Fin n → Bool) → (i : Fin n) →
    (OtherSlots i → CompactPosterior (SignedLiteralEdgeReport d)) →
      CompactPosterior (SignedLiteralEdgeReport d)

def publicSigns {d : ℕ} (side : Bool) (w : CountedReport (SignedLiteralEdgeReport d)) :
    Fin w.1 → Bool := fun i => if side then false else (w.2 i).1

def tiltedInputs {d : ℕ} (Γ : SignedReports d) (side : Bool)
    (p : AtWordPort (SignedLiteralEdgeReport d)) :
    Measure (OtherSlots p.2 → CompactPosterior (SignedLiteralEdgeReport d)) :=
  Measure.pi (fun k : OtherSlots p.2 =>
    posteriorPortTilt (Γ (!side) : Measure _) (p.1.2 k.val))

structure CountableFixed (d : ℕ) (Γ : SignedReports d) : Prop where
  bary : ∀ s j, posteriorBarycentre (Γ s : Measure _) j = signedActualEdgeLaw d {j}
  read : ∀ side : Bool, ∃ f : PortReader d,
    (∀ n signs i, Measurable (f n signs i)) ∧
    ∀ j, signedActualEdgeLaw d {j} ≠ 0 →
      posteriorPortTilt (Γ side : Measure _) j =
        Measure.sum fun p : AtWordPort (SignedLiteralEdgeReport d) =>
          markContinuation ((nativeLiteralWordSides d).law side) j {p} •
            (tiltedInputs Γ side p).map (f p.1.1 (publicSigns side p.1) p.2)

#print axioms CountableFixed.read
end Response.SATModel.ReverseReport

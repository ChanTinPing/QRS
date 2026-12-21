module

public import SATEnergyActualProjectedProfileDraft
public import Response.SATModel.Release
@[expose] public section

/-! A shared projection and fee offer for both sides. All letters
retain both warning bits, including the nonretained class. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Boundary
set_option Elab.async false
set_option maxHeartbeats 65000
variable (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ)

abbrev Payload (m : ℕ) := Fin (m + 1) × Bool × Bool

def keepReport (m : ℕ) (x : LiteralEdgeReport d) : Payload m :=
  (if h : e x < m then ⟨e x+1,by omega⟩ else 0,x.2)

theorem keep_meas (m : ℕ) : Measurable (keepReport d e m) := measurable_of_countable _
abbrev MacroN (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ) (m N : ℕ) :=
  integerMacroCount (typedCeil N (actualClWordRates d (keepReport d e m)))

def factory (d : ℕ) (e : LiteralEdgeReport d ↪ ℕ) (m D N : ℕ)
    [NeZero (MacroN d e m N)] (hs : ActualProfileSlack d D N (keepReport d e m)) :=
  fittedPaperFactoryOfActualProjection d D N (keep_meas d e m) hs

def Price (F : PaperFactory density) (ε : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b →
    (∀ μ : SAT.ChannelLaw, SAT.Calibrated prior μ → SAT.score rate μ < b) →
    F.sampler.FixedBound ((b+0+ε)*F.u/density)

def PriceOffer : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ e : LiteralEdgeReport d ↪ ℕ,
  ∀ᶠ m : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ (hm : NeZero (MacroN d e m N)) (hs : ActualProfileSlack d D N (keepReport d e m)),
      letI := hm
      Price (factory d e m D N hs) ε

#print axioms keep_meas
end Response.SATModel.EnergyBridge.WindowTrace

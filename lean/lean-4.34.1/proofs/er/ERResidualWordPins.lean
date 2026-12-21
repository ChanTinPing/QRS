module

public import ERResidualParts
public import ERReportActualRestoredRead
public import ERReportActualD2
@[expose] public section

/-! Pin transcripts depend on the retained letters alone. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

open Response.SATGraph.Pairing Response.Observation
variable {l k : ℕ} {d : ℝ}


variable {S Z₀ Y : Type} [Fintype S] [Fintype Z₀] [Nonempty A] [Nonempty S]
    {rev : A → A} {m h H : ℕ} (b : SingleStage rev Z₀ Y S m h H) (T : ℕ) [NeZero T]

def wordPins (w : S → A) : Probe.Law (ActualPins T S A) :=
  stacked (uniform (Fin T)) fun t => push (iid (uniform (S × A)) (Fin t.val))
    (fun x => pinEncoding w ∘ x)

theorem actual_word (z : Z₀) : actualStagePins b T z = wordPins T (b.words z) := by
  unfold actualStagePins wordPins
  congr 1
  funext t
  exact deterministic_colour_pins b.words z t.val

omit [Nonempty S] in
theorem old_word (z : Z₀) (R : Finset S) [Nonempty (OldSlots R)] :
    oldStagePins b R T z =
    push (wordPins T (keptWord R (b.words z))) (liftedActualPins R T) := by
  rw [← old_truthful_pin_lift]
  unfold wordPins
  congr 1
  congr 1
  funext t
  exact deterministic_colour_pins (fun x => keptWord R (b.words x)) z t.val

#print axioms old_word
end Response.ERLower.Macro

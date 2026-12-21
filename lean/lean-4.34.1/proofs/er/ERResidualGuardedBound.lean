module

public import ERResidualPinEdit
public import ERReportActualD2
@[expose] public section

/-! Uniform joint L1 estimate to a guarded old-prefix tape with actual old pins. -/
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
variable [Nonempty A] {l k : ℕ} {d : ℝ}


section
variable {Z₀ Y S D : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {m t h H : ℕ} {rev : A → A}
    (b : SingleStage rev Z₀ Y S (m+t) h H)
    (T : ℕ) [NeZero T] (R : Finset S) (r : S) (hr : r ∈ R)
    [Nonempty (OldSlots R)] (V : Z₀ → Prop) (a : ℝ) (tag : S → Y → D) (τ : D)

def guardedDistance :=
  posteriorL1 (letterNomination b T tag r τ) (guardedLetters b T R r hr V a)

theorem guarded_bound :
    guardedDistance b T R r hr V a tag τ ≤
    posteriorL1 (actualTypedBranchEmit b tag
      (fun x _ => actualPinnedStageEmission b T (b.raw x) (b.state x)) (r,τ))
      (guardedTape b T R r hr V a) := by
  rw [guardedDistance,nomination_project,guardedLetters,fromTape,fromTape]
  exact projection_l1 _ _ _
end


#print axioms guarded_bound
end Response.ERLower.Macro

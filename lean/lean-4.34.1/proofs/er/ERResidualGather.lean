module

public import ERResidualRestore
public import ERResidualBack
public import ERResidualGenerate
@[expose] public section

/-! The old graph row, its true pin transcript and an ordered
attachment form the visible output of the short experiment. -/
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

variable {Z₀ Y S J : Type} {rev : A → A} {m H t : ℕ}
  (R : Finset S) (r : S) (hr : r ∈ R)
  (e : Fin t ≃ SiblingSlots R r)
  [DecidableEq J] {root : J} (order : Fin t ≃ OtherPorts root)
variable [Fintype S] [Fintype Z₀] [Fintype Y]
  (u : SingleStage rev Z₀ Y (OldSlots R) m 0 H) (T : ℕ)
  [Fintype J] [Nonempty A] [NeZero H] [NeZero T] [Nonempty (OldSlots R)]
  (fresh : Probe.Law (J → A))

set_option maxHeartbeats 400000

def gatherSeen {X : Type} [Fintype X] [Nonempty X] (b : SingleStage rev Z₀ Y X m 0 H) :
    Probe.Law (Σ _ : b.Row, Σ _ : ActualPins T X A, Fin t → Fin H) :=
  stacked b.rowLaw fun y =>
    actualJointPinnedOffer (emptyFrame b y) fresh
      (oldOffer (emptyFrame b y) (otherWord order)) T

theorem gather_avg {X : Type} [Fintype X] [Nonempty X] (b : SingleStage rev Z₀ Y X m 0 H)
    (f : (y : b.Row) → ActualPins T X A → (Fin t → Fin H) → b.Inside y × (J → A) → ℝ) :
    avg (gatherSeen order T fresh b) (fun z =>
      let M := emptyFrame b z.1
      avg (jointPost fresh (oldOffer M (otherWord order)) (pinBelief M z.2.1) z.2.2)
        (f z.1 z.2.1 z.2.2)) =
    avg b.rowLaw (fun y => avg (b.posterior y) fun w => avg fresh fun v =>
      avg (oldOffer (emptyFrame b y) (otherWord order) w v) fun l =>
        avg (actualStagePins b T (b.raw w.val)) fun a => f y a l (w,v)) := by
  rw [gatherSeen, avg_stacked]
  apply congrArg (avg b.rowLaw)
  funext y
  exact generate_offer (emptyFrame b y) fresh (oldOffer (emptyFrame b y) (otherWord order)) T (f y)

#print axioms gather_avg
end Response.ERLower.Macro

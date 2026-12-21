module

public import ERResidualVisible
public import ERResidualPinBayes
public import ERResidualStage
@[expose] public section

/-! The real joint output used in physical comparisons has the same
conditional reads as the stage with a numbered row and true pins. -/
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
variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    [Nonempty A] {rev : A → A} {m h H T : ℕ} [NeZero H] [NeZero T]
    {U L : Type} [Fintype U] [Fintype L] (b : SingleStage rev Z₀ Y S m h H)
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)



abbrev PhysicalRecord (T : ℕ) (Y S A : Type) := Y × Graph S × ActualPins T S A

def physicalJoint (T : ℕ) [NeZero T] (prior : Probe.Law b.Hidden) :
    Probe.Law (PhysicalRecord T Y S A × Z₀) :=
  push (mix prior (fun x => actualPinnedStageEmission b T (b.raw x) (b.state x))) Prod.swap

def encode (o : obs b T) : PhysicalRecord T Y S A :=
  (o.1.val.1,o.1.val.2,o.2)

def tapePosterior (o : obs b T) : Probe.Law Z₀ :=
  push (pinned b u star layout o) (fun w => b.raw w.val)

omit [NeZero T] [NeZero H] [Nonempty A] [Nonempty S] in
theorem encode_inj : Function.Injective (encode b (T:=T)) := by
  rintro ⟨x,a⟩ ⟨y,c⟩ e
  have hxy : x = y := Subtype.ext (congrArg (fun o => (o.1,o.2.1)) e)
  have hac : a = c := congrArg (fun o => o.2.2) e
  subst y
  subst c
  rfl

theorem presents_physical (T : ℕ) [NeZero T] :
    Presents (physicalJoint b T b.original) (obsLaw b u star layout T)
      (encode b) (tapePosterior b u star layout) := by
  intro f
  rw [physicalJoint,avg_push,actual_pinned_emit_original b u star layout,obsLaw,avg_stacked]
  apply congrArg (avg b.rowLaw)
  funext y
  let M := b.physical_window y u star layout
  refine (pin_bayes M T (fun x a => f ((y.val.1,y.val.2,a),b.raw x.val))).trans ?_
  apply congrArg (avg (pinHistory M T))
  funext a
  rw [tapePosterior,avg_push]
  rfl

theorem read_physical (T : ℕ) [NeZero T] (f : PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ) :
    let J := physicalJoint b T b.original
    avg (observeJoint J) (fun o => f o (hiddenAfter J o)) =
      avg (obsLaw b u star layout T) (fun o => f (encode b o) (tapePosterior b u star layout o)) :=
  read_presentation _ _ _ _ (encode_inj b) (presents_physical b u star layout T) f

#print axioms read_physical
end Response.ERLower.Macro

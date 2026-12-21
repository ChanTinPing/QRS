module

public import ERResidualBridge
public import ERResidualBranch
@[expose] public section

/-! Transfer the difference on a supported branch in a single
comparison on the physical output. Both conditional tests use the
same new joint. -/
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
    [Nonempty A] {rev : A → A} {m h H : ℕ} [NeZero H]
    (b : SingleStage rev Z₀ Y S m h H) (T : ℕ) [NeZero T]


def outputDifference (s : S) (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ)
    (J : Probe.Law (PhysicalRecord T Y S A × Z₀)) :=
  avg (observeJoint J) (fun o => namedRead b T a g s o (hiddenAfter J o)) -
    avg (observeJoint J) (fun o => f (graphChannel b o (hiddenAfter J o)))

theorem branch_transfer (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S]
      [Nonempty S] {rev : A → A} {m h H : ℕ} [NeZero H]
      (b : SingleStage rev Z₀ Y S m h H) (T : ℕ) [NeZero T]
      (s : S) (prior : Probe.Law b.Hidden) (J : Probe.Law (PhysicalRecord T Y S A × Z₀)),
      posteriorL1 (physicalJoint b T prior) J ≤ δ →
      |(physicalRead b T prior (namedRead b T a g s) -
        physicalRead b T prior (fun o v => f (graphChannel b o v))) -
        outputDifference b T s a g f J| < ε := by
  obtain ⟨δ,hδ,rate⟩ := OutputPair.uniform_loss a g f he
  refine ⟨δ,hδ,?_⟩
  intro Z₀ Y S _ _ _ _ rev m h H _ b T _ s prior J le
  let B : OutputPair A := {
    O := PhysicalRecord T Y S A
    W := Z₀
    S := S
    J := physicalJoint b T prior
    K := J
    slots := graphDraw H
    word := fun _ i w => b.words w i
    root := fun _ => s }
  exact rate B le

#print axioms branch_transfer
end Response.ERLower.Macro

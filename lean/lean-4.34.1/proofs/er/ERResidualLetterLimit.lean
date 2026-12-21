module

public import ERResidualTape
@[expose] public section

/-! Both physical tests are continuous under joint L1 after projecting to letters. -/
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



variable {Y S : Type} [Fintype Y] [Fintype S] [Nonempty S]

def letterGap (T H : ℕ) [NeZero H] (r : S) (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ)
    (J : Probe.Law (PhysicalRecord T Y S A × (S → A))) :=
  avg (observeJoint J) (fun o => letterRead T H r a g f o (hiddenAfter J o))

theorem letters_transfer (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Y S : Type} [Fintype Y] [Fintype S]
      [Nonempty S] (T H : ℕ) [NeZero H]
      (r : S) (J K : Probe.Law (PhysicalRecord T Y S A × (S → A))),
      posteriorL1 J K ≤ δ → |letterGap T H r a g f J - letterGap T H r a g f K| < ε := by
  obtain ⟨δ,hδ,rate⟩ := OutputPair.uniform_loss a g f he
  refine ⟨δ,hδ,?_⟩
  intro Y S _ _ _ T H _ r J K le
  let B : OutputPair A := {
    O := PhysicalRecord T Y S A
    W := S → A
    S := S
    J := J
    K := K
    slots := graphDraw H
    word := fun _ i w => w i
    root := fun _ => r }
  simp only [letterGap,letterRead,Reverse.avg_sub]
  exact rate B le

#print axioms letters_transfer
end Response.ERLower.Macro

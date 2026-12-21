module

public import ERResidualHasShort
public import ERResidualReductionBranch
public import ERReportLateGeometry
@[expose] public section

/-! It suffices to exhibit the physical comparison for one supported type at a time. -/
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

open Response.SATGraph.Pairing
variable [Nonempty A] {l k : ℕ} {d : ℝ}


variable {hd : 0 < d} {π : Stars l A k} {rev : A → A}

def letterNomination {Z₀ Y S D : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {m h H : ℕ} (u : SingleStage rev Z₀ Y S m h H) (T : ℕ) [NeZero T]
    (tag : S → Y → D) (r : S) (τ : D) :=
  letterJoint (physicalJoint u T (trulyRootedNomination u tag r τ)) u.words

set_option maxHeartbeats 650000

def namedJoint {j m h : ℕ} {ρ : ℝ} [Nonempty (Slots (j*B l))] (b : Buffer hd π rev j m h ρ) (T : ℕ) [NeZero T]
    (r : Slots (j*B l)) (τ : FactoryPort l) :=
  letterNomination b.trial T socketAt r τ

theorem branch_on_letters {j m h : ℕ} {ρ : ℝ} [Nonempty (Slots (j*B l))] [NeZero (2*h)]
    (b : Buffer hd π rev j m h ρ) (T : ℕ) [NeZero T] (r : Slots (j*B l)) (τ : FactoryPort l)
    (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) :
    branchGap b T a g r τ =
      letterGap T (2*h) r a g (socketPrice hd π rev a g τ) (namedJoint b T r τ) :=
  output_on_letters b.trial T r a g (socketPrice hd π rev a g τ) _

def firstCount (l i j t : ℕ) := j*B l-(hiddenPairs l i+B l)-t

def PhysicalComparison (hd : 0 < d) (π : Stars l A k) (rev : A → A) :=
  ∀ (τ : FactoryPort l) (δ : ℝ), 0 < δ → ∀ᶠ i in atTop, ∀ j ≤ N d l i,
    earlyPairs l i ≤ j*B l →
    ∀ [Nonempty (Slots (j*B l))] [NeZero (reserveSlots l i)] [NeZero (depths i)]
      (b : Buffer hd π rev j (firstCount l i j τ.1.val + τ.1.val)
        (hiddenPairs l i+B l) (radius i)) (r : Slots (j*B l)),
      0 < (actualNominationLaw b.trial socketAt).w (r,τ) →
      HasShort π rev i τ b.trial r δ (namedJoint b (depths i) r τ)

#print axioms branch_on_letters
end Response.ERLower.Macro

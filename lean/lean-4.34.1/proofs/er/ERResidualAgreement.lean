module

public import ERResidualGuardSlack
public import ERResidualEmit
public import ERReportActualD2
@[expose] public section

/-! The only remaining identification concerns the guarded finite experiment. -/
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


def Matches {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {rev : A → A} {n h H T : ℕ} [NeZero T]
    (π : Stars l A k) (τ : FactoryPort l) (b : SingleStage rev Z₀ Y S (n+τ.1.val) h H)
    (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin τ.1.val ≃ SiblingSlots R r)
    (order : Fin τ.1.val ≃ OtherPorts τ.2) [Nonempty (OldSlots R)] [NeZero (H+τ.1.val-1)]
    (V : Z₀ → Prop) (a : ℝ) (hH : 0 < H) :=
    ∀ (safe : bad (prefixLaw (after b.q (keep V)) b.requests n)
        (oldBandEvent (rev:=rev) R b.words b.requests a) < 1)
      (fit : ∀ x : Z₀ × (Fin n → A),
        oldBandEvent (rev:=rev) R b.words b.requests a x →
        ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (b.words x.1)) s),
      let u := trueShortOldStage b R r hr e V a hH safe fit
      guardedLetters b T R r hr V a =
        restoredJoint R r hr e order u T (tagWord π τ.1)

def RoomFor {S : Type} [Fintype S] (R : Finset S) (t n : ℕ) (a p₀ : ℝ) :=
  (t:ℝ)+2*a ≤ ((Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ))*p₀

def GuardAgrees (hd : 0 < d) (π : Stars l A k) (rev : A → A) :=
  ∀ {j n H T : ℕ} {ρ : ℝ} [Nonempty (Slots (j*B l))] [NeZero T]
    (z : Z l) (b : Buffer hd π rev j (n+z.val) H ρ) (r : Slots (j*B l))
    [Nonempty (OldSlots (trueNominalStar r z))] [NeZero (2*H+z.val-1)]
    (a : ℝ) (hH : 0 < 2*H) {p₀ : ℝ} (_hp : 0 < p₀) (_hp₀ : ∀ s, p₀ ≤ b.trial.requests.w s)
    (_slack : RoomFor (trueNominalStar r z) z.val n a p₀),
    Matches (T:=T) π ⟨z,nominalPortAddress r z⟩ b.trial (trueNominalStar r z) r
      (true_nominal_root_mem r z) (trueNominalSiblings r z) (nominalFreshCoordinates r z)
      (physicalNominationGuard z b r) a hH

end Response.ERLower.Macro

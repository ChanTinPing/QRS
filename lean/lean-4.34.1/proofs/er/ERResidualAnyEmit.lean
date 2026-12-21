module

public import ERResidualGuardedBound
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


theorem all_pins (e : Fin t ≃ SiblingSlots R r)
    (safe : bad (prefixLaw (after b.q (keep V)) b.requests (m+t)) b.event < 1)
    {δ c : ℝ} (hc : c = Fintype.card S)
    (step : ∀ {O : Type} [Fintype O]
      (E F : (x : Z₀) → Pairing rev (b.words x) → Probe.Law O)
      (fallback : Z₀ → Counts (RequestOrbit rev) → Probe.Law O),
      (∀ x P, posteriorL1 (E x P) (F x P) ≤ 2*(T:ℝ)*((t+1:ℕ):ℝ)/c) →
      let b' := fixedVisibleStage b V safe
      let q := prefixLaw b'.q b'.requests m
      let guard := oldBandEvent (rev:=rev) R b'.words b'.requests a
      posteriorL1 (actualTypedBranchEmit b tag
        (fun x _ => E (b.raw x) (b.state x)) (r,τ))
        (mix (after q (keep guard)) (trueShortReattachKernel b' R r hr F fallback)) ≤ δ) :
    guardedDistance b T R r hr V a tag τ ≤ δ := by
  refine (guarded_bound ..).trans ?_
  let F := oldPinnedStageEmission b R T
  exact step (actualPinnedStageEmission b T) F (fun x _ => F x (blank rev (b.words x)))
    (fun x P => by rw [hc]; exact pin_edit b T R r hr e x P)

end
#print axioms all_pins
end Response.ERLower.Macro

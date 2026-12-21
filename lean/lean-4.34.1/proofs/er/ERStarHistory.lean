module

public import ERBandSteps
public import ERPathExterior
@[expose] public section

/-! It suffices to check a local two-port estimate and the physical
entropy increments for the chosen family of stars. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} [NeZero k]
    {C J : ℕ → Type} [∀ l, Fintype (C l)] [∀ l, Fintype (J l)]
    (hd : 0 < d) (rev : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)
    (send : ∀ l, C l → Option (Fin k)) (key : ∀ l, C l → J l)

theorem repair_of_history (win : SoftWindow ((k:ℝ)-1) d)
    (hr : ∀ l, Function.Involutive (rev l))
    (valid : ∀ᶠ l in atTop, starRules (rev l) (send l) (P l))
    (sym : ∀ᶠ l in atTop, ∀ b, supply hd (P l) (rev l b) = supply hd (P l) b)
    (pos : ∀ᶠ l in atTop, ∀ b, 0 < supply hd (P l) b)
    (bounds : HistoryBound hd rev P send key)
    (steps : Steps hd rev P) : RawRepair k d :=
  repair_of_stars hd rev P hr send valid sym
    (paths_of_history hd win rev P send key valid sym bounds)
    (late_of_steps hd rev P hr sym pos steps)

#print axioms repair_of_history
end Response.ERLower.Macro

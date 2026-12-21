module

public import ERResidualTwoMove
public import ERResidualShortRead
@[expose] public section

/-! Compare moments on the physical graph and the old pool with the same posterior. -/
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

-- Match the equality instance used by SingleStage.rowLaw over an abstract slot type.
local instance (priority := high) readDecidable (s : Finset S) : DecidableEq (OldSlots s) :=
  Classical.typeDecidableEq _


theorem restored_move [Nonempty S] (room : ∀ x : u.Hidden, ∀ a, t ≤ (u.state x).stock a)
    (N : ℕ) [NeZero N] (hc : N + t = H + 1) (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ)
    {ε : ℝ} (move : ∀ Γ Δ : Channel A, (∀ j,
      |momentRead j Γ - momentRead j Δ| ≤ testSize j * (2 * ((t:ℝ)+1) / N)) →
      ∀ x : A → ℝ, |(clippedMonomial a x * g Γ - f Γ) -
        (clippedMonomial a x * g Δ - f Δ)| ≤ ε) :
    |letterGap T N r a g f (restoredJoint R r hr e order u T fresh) -
      avg (shortSeen R order u T fresh) (shortRead R order u T fresh a g f)| ≤ ε := by
  rw [restored_read,← Reverse.avg_sub]
  refine (Reverse.avg_abs _ (fun _ => le_rfl)).trans ?_
  apply short_bound order T fresh u room
  intro o ho
  rw [letterRead,restored_root_read]
  exact move _ _ (restored_moment R r hr e order u T fresh hc o ho) _

#print axioms restored_move
end Response.ERLower.Macro

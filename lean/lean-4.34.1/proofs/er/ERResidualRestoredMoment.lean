module

public import ERResidualJoined
public import ERResidualTape
public import ERResidualHoleDrift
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
local instance (priority := high) driftDecidable (s : Finset S) : DecidableEq (OldSlots s) :=
  Classical.typeDecidableEq _


omit [Nonempty A] in
theorem clipped_size (j : A →₀ ℕ) (x : A → ℝ) : |clippedMonomial j x| ≤ testSize j := by
  have h := (unitMonomial j).bounded x
  change |clippedMonomial j x / testSize j| ≤ 1 at h
  rw [abs_div,abs_of_pos (testSize_pos j),div_le_iff₀ (testSize_pos j),one_mul] at h
  exact h

def shortChannel (o : OldRecord R u T t) :=
  uncentered (emptyFrame u o.1) (push (shortBelief R order u T fresh o) Prod.fst)

omit [NeZero T] in
theorem restored_moment [Nonempty S] {N : ℕ} [NeZero N] (hc : N + t = H + 1)
    (o : OldRecord R u T t) (ho : Function.Injective o.2.2) (j : A →₀ ℕ) :
    |momentRead j (letterChannel T N (restoreCode R r hr e u T o)
      (restoredBelief R r hr e order u T fresh o)) -
      momentRead j (shortChannel R order u T fresh o)| ≤
      testSize j * (2 * ((t:ℝ)+1) / N) := by
  let d := u.holeNumbering o.1
  let v := fun k => (d (o.2.2 (e.symm k))).val
  have hv : Function.Injective v := Subtype.val_injective.comp
    (d.injective.comp (ho.comp e.symm.injective))
  let f (s : S) := clippedMonomial j
    (push (restoredBelief R r hr e order u T fresh o) (fun w => w s)).w
  have h := graph_average_move R r hr e o.1.val.2 v d
    (restoreCode R r hr e u T o) rfl hv (fun k => (d (o.2.2 (e.symm k))).property)
    hc f (fun _ => clipped_size j _)
  simp only [momentRead,letterChannel,shortChannel,uncentered,jointChannel,atoms_read]
  simp only [f,restored_old_read] at h
  exact h

#print axioms restored_moment
end Response.ERLower.Macro

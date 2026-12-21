module

public import ERResidualRestoredMoment
public import ERResidualLetterLimit
public import ERResidualSupported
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
local instance (priority := high) paidDecidable (s : Finset S) : DecidableEq (OldSlots s) :=
  Classical.typeDecidableEq _


def shortRead (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ) (o : OldRecord R u T t) :=
  let Γ := shortChannel R order u T fresh o
  clippedMonomial a (push (shortBelief R order u T fresh o) (fun w => w.2 root)).w *
    g Γ - f Γ

theorem restored_read [Nonempty S] (N : ℕ) [NeZero N]
    (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ) :
    letterGap T N r a g f (restoredJoint R r hr e order u T fresh) =
      avg (shortSeen R order u T fresh) (fun o =>
        letterRead T N r a g f (restoreCode R r hr e u T o)
          (restoredBelief R r hr e order u T fresh o)) :=
  read_presentation _ _ _ _ (restoreCode_inj R r hr e u T)
    (restored_presentation R r hr e order u T fresh) (letterRead T N r a g f)

theorem short_read_post {l k : ℕ} {d : ℝ} (hd : 0 < d) (π : Stars l A k)
    (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)
    (τ : FactoryPort l) (idx : Fin τ.1.val ≃ OtherPorts τ.2) :
    avg (shortSeen R idx u T (tagWord π τ.1))
      (shortRead R idx u T (tagWord π τ.1) a g (socketPrice hd π rev a g τ)) =
    postGap u hd π T a g τ idx := by
  erw [shortSeen,gatherSeen,avg_stacked,postGap,observedRows,postRows,← Reverse.avg_sub]
  apply congrArg (avg u.rowLaw)
  funext y
  simp only [observedMonomial,postPrice,← Reverse.avg_sub]
  rfl

#print axioms short_read_post
#print axioms restored_read
end Response.ERLower.Macro

module

public import ERResidualGather
@[expose] public section

/-! The old graph row, its true pin transcript and an ordered
attachment form the visible output of the short experiment. -/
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
local instance (priority := high) oldDecidable (s : Finset S) : DecidableEq (OldSlots s) :=
  Classical.typeDecidableEq _

def shortSeen : Probe.Law (OldRecord R u T t) :=
  gatherSeen order T fresh u

def shortBelief (o : OldRecord R u T t) : Probe.Law (u.Inside o.1 × (J → A)) :=
  let M := emptyFrame u o.1
  jointPost fresh (oldOffer M (otherWord order)) (pinBelief M o.2.1) o.2.2

def restoredBelief (o : OldRecord R u T t) : Probe.Law (S → A) :=
  push (shortBelief R order u T fresh o) (fun w =>
    restoreLetters R r hr e order (u.tags w.1.val) w.2)

def restoredJoint : Probe.Law (PhysicalRecord T Y S A × (S → A)) :=
  mix (shortSeen R order u T fresh) fun o =>
    push (restoredBelief R r hr e order u T fresh o)
      (fun w => (restoreCode R r hr e u T o,w))

theorem restored_presentation :
    Presents (restoredJoint R r hr e order u T fresh) (shortSeen R order u T fresh)
      (restoreCode R r hr e u T) (restoredBelief R r hr e order u T fresh) := by
  intro f
  simp only [restoredJoint,avg_mix,avg_push]

omit [NeZero T] in
theorem restored_root_read (o : OldRecord R u T t) :
    push (restoredBelief R r hr e order u T fresh o) (fun w => w r) =
      push (shortBelief R order u T fresh o) (fun w => w.2 root) := by
  apply law_ext
  intro f
  simp only [restoredBelief,avg_push,restore_root]

omit [NeZero T] in
theorem restored_old_read (o : OldRecord R u T t) (i : OldSlots R) :
    push (restoredBelief R r hr e order u T fresh o) (fun w => w i.val) =
      push (push (shortBelief R order u T fresh o) Prod.fst) (fun x => u.tags x.val i) := by
  apply law_ext
  intro f
  simp only [restoredBelief,avg_push,restore_old]

theorem restored_generate (F : PhysicalRecord T Y S A × (S → A) → ℝ) :
    avg (restoredJoint R r hr e order u T fresh) F =
      avg u.rowLaw (fun y => avg (u.posterior y) fun w => avg fresh fun v =>
        avg (oldOffer (emptyFrame u y) (otherWord order) w v) fun l =>
          avg (actualStagePins u T (u.raw w.val)) fun a =>
            F (restoreCode R r hr e u T ⟨y,a,l⟩, restoreLetters R r hr e order (u.tags w.val) v)) := by
  simp only [restoredJoint,avg_mix,avg_push,restoredBelief]
  exact gather_avg order T fresh u (fun y a l w =>
    F (restoreCode R r hr e u T ⟨y,a,l⟩,restoreLetters R r hr e order (u.tags w.1.val) w.2))

#print axioms restored_generate
#print axioms restored_presentation
#print axioms restored_old_read
end Response.ERLower.Macro

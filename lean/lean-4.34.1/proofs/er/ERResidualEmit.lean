module

public import ERResidualJoined
@[expose] public section

/-! Sample the actual shorter stage and a uniform legal attachment. -/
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
local instance (priority := high) shortDecidable (s : Finset S) : DecidableEq (OldSlots s) :=
  Classical.typeDecidableEq _


variable (room : ∀ x : u.Hidden, ∀ a, t ≤ (u.state x).stock a)

def literalEmit (x : u.Hidden) (v : J → A) (loc : Fin t → OldSlots R)
    (a : ActualPins T (OldSlots R) A) : PhysicalRecord T Y S A × (S → A) :=
  ((u.label (u.raw x),encodedActualGraph R r hr ((u.state x).adj,loc ∘ e.symm), restorePins R a),
    restoreLetters R r hr e order (u.tags x) v)

def shortAttach (x : u.Hidden) (v : J → A) :=
  letI := buffer_attachment (u.state x) (otherWord order v)
    (fun a => by rw [Fintype.card_fin]; exact room x a)
  uniform (Pairing.Attachment (u.state x) (otherWord order v))

theorem restored_original (F : PhysicalRecord T Y S A × (S → A) → ℝ) :
    avg (restoredJoint R r hr e order u T fresh) F =
      avg u.original (fun x => avg fresh fun v =>
        avg (shortAttach R order u room x v) fun att =>
          avg (actualStagePins u T (u.raw x)) fun a =>
            F (literalEmit R r hr e order u T x v att.old a)) := by
  rw [restored_generate]
  refine Eq.trans ?_ (u.actual_row_average (fun _ x => avg fresh fun v =>
    avg (shortAttach R order u room x v) fun att =>
      avg (actualStagePins u T (u.raw x)) fun a =>
        F (literalEmit R r hr e order u T x v att.old a)))
  apply congrArg (avg u.rowLaw)
  funext y
  apply congrArg (avg (u.posterior y))
  funext w
  apply congrArg (avg fresh)
  funext v
  let M := emptyFrame u y
  let _ : Nonempty (Pairing.Attachment (M.pool w) (otherWord order v)) :=
    buffer_attachment (u.state w.val) (otherWord order v)
    (fun a => by rw [Fintype.card_fin]; exact room w.val a)
  refine Eq.trans ?_ ((onePoolTable (A:=A) M.numbering).rows M.words w (M.pool w)
    (onePoolTable_exact M.holes _ (M.common w)) (otherWord order v)
    (fun loc => avg (actualStagePins u T (u.raw w.val)) fun a =>
      F (literalEmit R r hr e order u T w.val v loc a)))
  apply congrArg (avg (oldOffer M (otherWord order) w v))
  funext loc
  apply congrArg (avg (actualStagePins u T (u.raw w.val)))
  funext a
  have h : (u.label (u.raw w.val),(u.state w.val).adj) = y.val := w.property
  have hl : u.label (u.raw w.val) = y.val.1 := congrArg Prod.fst h
  have hg : (u.state w.val).adj = y.val.2 := congrArg Prod.snd h
  rw [literalEmit,hl,hg]
  rfl

#print axioms restored_original
end Response.ERLower.Macro

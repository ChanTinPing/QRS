module

public import ERReportPhysicalObserved
@[expose] public section

/-! Checked at the literal matching and compatible injection in
`actualOldUniformContinuation`: the postattachment observation used
by the guarded target encodes the same paid location and old pins. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
open Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A Y : Type} [Fintype S] [Fintype A] {rev : A → A} {w : S → A}
    (R : Finset S) (r : S) (hr : r ∈ R) (revok : Function.Involutive rev) (k : A → ℕ)
    (Q : Pool rev (keptWord R w) (fun s => demand rev (attachedWord R r w) s + k s))
    (att : Attachment Q.val (attachedWord R r w))

omit [Fintype A] in
theorem actual_old_attachment_restored_read (T : ℕ)
    (pins : ActualPins T (OldSlots R) A) (label : Y) :
    let P := poolEquiv revok (keptWord R w) (attachedWord R r w) k ⟨Q,att⟩
    (label,(restoreActualPairing R r hr k P).adj,liftedActualPins R T pins) =
     encodeParentVisible R r hr T (label,(Q.val.adj,att.old),pins) := by
  dsimp only
  rw [actual_restored_visible_record R r hr revok]
  change (label,encodedActualGraph R r hr
    (Q.val.adj,
      ((Q.val.attach att revok).links (Q.val.attach_external att revok)).old),
    liftedActualPins R T pins) =
     (label,encodedActualGraph R r hr (Q.val.adj,att.old),liftedActualPins R T pins)
  rw [Pairing.links_attach]

end Response.ERLower.ReportFixed
#print axioms Response.ERLower.ReportFixed.actual_old_attachment_restored_read

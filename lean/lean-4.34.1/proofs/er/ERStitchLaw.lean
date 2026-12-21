module

public import ERStitchRow
@[expose] public section

/-! The prefix-conditioned receipt is a deterministic reading of
the repaired window, including the public label and pin answers. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S L U : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype Y]
    [Fintype L] [Fintype U] [Nonempty S] [Nonempty A] {rev : A → A} {m h H : ℕ}
    (B : SingleStage rev Z Y S m h H) (u : Probe.Law U) (star : U → Fin h → A)
    (layout : L × Bool ≃ Fin h)

variable {O : Type} [Fintype O] (fallback : Probe.Law (RawReceipt Z S L))
    (t : ℕ) (view : Y → Window.Transcript (S × A) t → O)

def wiredLabel (z : Z) := push (B.readPins t z) (view (B.label z))

def readStitch (x : StitchLog Y S A L t) :=
  ((view x.1 x.2.1,x.2.2.1),x.2.2.2)

set_option maxHeartbeats 600000 in
theorem prefix_output :
    SATGraph.mix (B.repairPrefix id fallback) (release (B.wiredLabel t view)) =
      push (B.rowRepair u star layout t) (readStitch t view) := by
  apply law_ext
  intro F
  have size := (Fintype.card_congr layout).trans (Fintype.card_fin _)
  rw [avg_mix,repair_prefix_actual B size,avg_push,row_actual]
  apply congrArg (avg B.original)
  funext w
  simp only [release,wiredLabel,avg_push,readRepair,sewSample,readStitch,id_eq]
  rw [Probe.swap]
  apply congrArg (avg (iid B.requests L))
  funext a
  rw [Probe.swap]
  rfl

theorem prefix_output_le :
    entropy (SATGraph.mix (B.repairPrefix id fallback) (release (B.wiredLabel t view))) ≤
      entropy (B.rowRepair u star layout t) := by
  rw [B.prefix_output u star layout fallback t view]
  exact entropy_push_le _ _

#print axioms prefix_output_le
end Response.ERLower.SingleStage

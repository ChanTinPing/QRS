module

public import ERStitch
@[expose] public section

/-! Conditional repair billing agrees with sampling from the latent row. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S L U : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype Y]
    [Fintype L] [Fintype U] [Nonempty S] [Nonempty A] {rev : A → A} {m h H : ℕ}
    (B : SingleStage rev Z Y S m h H) (u : Probe.Law U) (star : U → Fin h → A)
    (layout : L × Bool ≃ Fin h)

set_option maxHeartbeats 600000 in
theorem row_actual (t : ℕ) (F : StitchLog Y S A L t → ℝ) :
    avg (B.rowRepair u star layout t) F =
      avg B.original (fun w => B.readRepair layout t w F) := by
  have act := B.actual_row_average (fun _ w => B.readRepair layout t w F)
  refine Eq.trans ?_ act
  rw [rowRepair,announce,avg_push,avg_joint]
  apply congrArg (avg B.rowLaw)
  funext y
  let M := (B.physical_window y u star layout).window
  change avg (M.repaired (uniform (S × A)) t) (fun v => F (y.val.1,v)) = _
  rw [Window.repaired,avg_mix]
  apply congrArg (avg (B.posterior y))
  funext w
  rw [wire,avg_joint,readRepair]
  apply congrArg (avg (B.readPins t (B.raw w.val)))
  funext p
  rw [Printing.printLaw,avg_mix]
  apply congrArg (avg (iid B.requests L))
  funext r
  rw [avg_push,sewSample,avg_push]
  have graph : y.val.2 = (B.state w.val).adj := (congrArg Prod.snd w.property).symm
  have label : y.val.1 = B.label (B.raw w.val) := (congrArg Prod.fst w.property).symm
  have inst := B.drawing (Fintype.card_congr layout |>.trans (Fintype.card_fin _)) w.val r
  have att : Nonempty (Pairing.Attachment (B.state w.val) (Pairing.asks rev r ∘ layout.symm)) :=
    Nonempty.map ((B.state w.val).recode layout r) inst
  change avg (uniform (Pairing.Attachment (B.state w.val) (Pairing.asks rev r ∘ layout.symm)))
    (fun d => F (y.val.1,p,Graph.stitch layout y.val.2 d.old)) = _
  rw [graph,label]
  exact (B.state w.val).mean_stitch B.hr layout r (fun g => F (B.label (B.raw w.val),p,g))

#print axioms row_actual
end Response.ERLower.SingleStage

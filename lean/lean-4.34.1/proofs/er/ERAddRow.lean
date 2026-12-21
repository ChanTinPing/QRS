module

public import ERStitch
public import Response.ERLower.FreshOrder
@[expose] public section

/-! Average over the posterior before comparing the actual addition
with the unconstrained enlarged pool. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S L U : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype Y]
    [Fintype L] [Fintype U] [Nonempty S] [Nonempty A] {rev : A → A} {m h H : ℕ}
    (B : SingleStage rev Z Y S m h H) (u : Probe.Law U) (star : U → Fin h → A)
    (layout : L × Bool ≃ Fin h)

abbrev AddLog (Y S A : Type) (h t : ℕ) :=
  Y × Window.Transcript (S × A) t × Graph (S ⊕ Fin h)

def rowAdd (t : ℕ) : Probe.Law (AddLog Y S A h t) :=
  announce B.rowLaw (fun y => y.val.1) (fun y =>
    (B.physical_window y u star layout).window.bigger (uniform (S × A)) t)

def attachLaw (w : B.Hidden) (v : Fin h → A) :=
  have : Nonempty (Attachment (B.state w) v) :=
    buffer_attachment _ _ (fun a => by rw [Fintype.card_fin]; exact B.stock_buffer w a)
  push (uniform (Attachment (B.state w) v)) (fun d => ((B.state w).attach d B.hr).adj)

def readAdd (t : ℕ) (w : B.Hidden) (F : AddLog Y S A h t → ℝ) :=
  avg (B.readPins t (B.raw w)) (fun o => avg u (fun z =>
    avg (B.attachLaw w (star z)) (fun g => F (B.label (B.raw w),o,g))))

set_option maxHeartbeats 600000 in
theorem add_actual (t : ℕ) (F : AddLog Y S A h t → ℝ) :
    avg (B.rowAdd u star layout t) F =
      avg B.original (fun w => B.readAdd u star t w F) := by
  have act := B.actual_row_average (fun _ w => B.readAdd u star t w F)
  refine Eq.trans ?_ act
  rw [rowAdd,announce,avg_push,avg_joint]
  apply congrArg (avg B.rowLaw)
  funext y
  let M := (B.physical_window y u star layout).window
  change avg (M.bigger (uniform (S × A)) t) (fun v => F (y.val.1,v)) = _
  rw [Window.bigger,avg_mix]
  apply congrArg (avg (B.posterior y))
  funext w
  rw [wire,avg_joint,readAdd]
  apply congrArg (avg (B.readPins t (B.raw w.val)))
  funext p
  rw [Printing.printLaw,avg_mix]
  apply congrArg (avg u)
  funext z
  rw [avg_push,attachLaw,avg_push]
  have graph : y.val.2 = (B.state w.val).adj := (congrArg Prod.snd w.property).symm
  have label : y.val.1 = B.label (B.raw w.val) := (congrArg Prod.fst w.property).symm
  have att : Nonempty (Attachment (B.state w.val) (star z)) :=
    buffer_attachment _ _ (fun a => by rw [Fintype.card_fin]; exact B.stock_buffer w.val a)
  apply congrArg (avg (uniform (Attachment (B.state w.val) (star z))))
  funext d
  change F (y.val.1,p,Graph.grow y.val.2 d.old) = _
  rw [graph,label]
  exact congrArg (fun g => F (B.label (B.raw w.val),p,g)) ((B.state w.val).grow_eq B.hr d)

#print axioms add_actual
end Response.ERLower.SingleStage

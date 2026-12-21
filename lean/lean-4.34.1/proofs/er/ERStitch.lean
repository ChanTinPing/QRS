module

public import ERReceiptLaw
public import Response.ERLower.ObservedLedger
@[expose] public section

/-! Marginalizing the posterior restores the ordered repair on
the actual graph. The old port questions remain visible. -/
noncomputable section
namespace Response.ERLower.SingleStage
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open scoped Classical

variable {A Z Y S L U : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype Y]
    [Fintype L] [Fintype U] [Nonempty S] [Nonempty A] {rev : A → A} {m h H : ℕ} [NeZero H]
    (B : SingleStage rev Z Y S m h H) (u : Probe.Law U) (star : U → Fin h → A)
    (layout : L × Bool ≃ Fin h)

abbrev StitchLog (Y S A L : Type) (t : ℕ) :=
  Y × Window.Transcript (S × A) t × Graph S × (L → S × S)

def readPins (t : ℕ) (z : Z) :=
  pins (uniform (S × A)) (Tables.colour B.words) t z

def sewSample (layout : L × Bool ≃ Fin h) (w : B.Hidden) (r : L → A) : Probe.Law (Graph S × (L → S × S)) :=
  have : Nonempty ((B.state w).Order r) := B.drawing (Fintype.card_congr layout |>.trans
    (Fintype.card_fin _)) w r
  push (uniform ((B.state w).Order r)) (fun d =>
    (((B.state w).sew d B.hr).adj,(B.state w).ordered d))

def readRepair (layout : L × Bool ≃ Fin h) (t : ℕ) (w : B.Hidden) (F : StitchLog Y S A L t → ℝ) :=
  avg (B.readPins t (B.raw w)) (fun o => avg (iid B.requests L) (fun r =>
    avg (B.sewSample layout w r) (fun g => F (B.label (B.raw w),o,g))))

def rowRepair (t : ℕ) : Probe.Law (StitchLog Y S A L t) :=
  announce B.rowLaw (fun y => y.val.1) (fun y =>
    (B.physical_window y u star layout).window.repaired (uniform (S × A)) t)

#print axioms rowRepair
end Response.ERLower.SingleStage

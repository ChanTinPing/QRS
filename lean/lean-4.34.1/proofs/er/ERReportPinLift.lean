module

public import ERReportPinnedPhysical
public import ERReportRestoredVisible
@[expose] public section

/-! Retaining original physical addresses is a lossless recoding of the
old-stage transcript. Receivers see the same depth and replies, not
a newly sampled set of old queries. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
open Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A : Type} (R : Finset S)

def liftedActualPins (T : ℕ) (a : ActualPins T (OldSlots R) A) : ActualPins T S A :=
  ⟨a.1,fun i => (keepAddress R (a.2 i).1,(a.2 i).2)⟩

theorem liftedActualPins_injective (T : ℕ) :
    Function.Injective (liftedActualPins (A:=A) R T) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ he
  have e := congrArg Sigma.fst he
  change t = u at e
  subst u
  apply congrArg (Sigma.mk t)
  funext i
  have equ : (fun j => (keepAddress R (x j).1,(x j).2)) =
      (fun j => (keepAddress R (y j).1,(y j).2)) := by
    exact eq_of_heq (Sigma.mk.inj he).2
  have eq := congrFun equ i
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply Subtype.ext
    exact congrArg (fun a => a.1.1) eq
  · exact congrArg (fun a => a.1.2) eq
  · exact congrArg (fun a : (S × A) × Bool => a.2) eq

variable {Z Y : Type} [Fintype A] [Fintype S] [Fintype Z] [Nonempty A]
    [Nonempty S] [Nonempty (OldSlots R)] {rev : A → A} {m h H : ℕ}
    (B : SingleStage rev Z Y S m h H)

omit [Nonempty S] in
theorem old_truthful_pin_lift (T : ℕ) [NeZero T] (z : Z) :
    push (stacked (Probe.uniform (Fin T)) (fun t =>
      pins (Probe.uniform (OldSlots R × A))
        (Tables.colour (fun z => keptWord R (B.words z))) t.val z)) (liftedActualPins R T) =
    oldStagePins B R T z := by
  apply law_ext
  intro F
  rw [avg_push,oldStagePins,avg_stacked,avg_stacked]
  apply congrArg (avg (Probe.uniform (Fin T)))
  funext t
  rw [deterministic_colour_pins,avg_push,avg_push]
  rfl

end Response.ERLower.ReportFixed
#print axioms Response.ERLower.ReportFixed.liftedActualPins_injective
#print axioms Response.ERLower.ReportFixed.old_truthful_pin_lift

module

public import ERResidualPost
public import ERResidualPinBayes
public import Response.SATGraph.OpenReport
public import Response.ER.Priced
@[expose] public section

/-! Sample first from the old and fresh tapes, then the siblings and pins. -/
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
variable {I S L W U V O F : Type} {rev : A → A} {h : ℕ}
  [Fintype S] [Fintype W] [Fintype U] [Fintype V] [Fintype O] [Fintype F]
  [Nonempty A] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)
  (fresh : Probe.Law F) (K : W → F → Probe.Law O)

theorem generate_offer (T : ℕ) [NeZero T] (f : ActualPins T S A → O → W × F → ℝ) :
    avg (actualJointPinnedOffer M fresh K T) (fun z =>
      avg (jointPost fresh K (pinBelief M z.1) z.2) (f z.1 z.2)) =
    avg M.base (fun w => avg fresh (fun v => avg (K w v) (fun o =>
      avg (stacked (uniform (Fin T))
        (fun t => pins (uniform (S × A)) M.window.query t.val w))
        (fun a => f a o (w,v))))) := by
  rw [actualJointPinnedOffer,avg_stacked]
  trans avg M.base (fun w => avg (stacked (uniform (Fin T))
      (fun t => pins (uniform (S × A)) M.window.query t.val w))
      (fun a => avg fresh (fun v => avg (K w v) (fun o => f a o (w,v)))))
  · refine Eq.trans ?_ (pin_bayes M T (fun w a =>
      avg fresh (fun v => avg (K w v) (fun o => f a o (w,v))))).symm
    apply congrArg (avg (pinHistory M T))
    funext a
    refine (reverse_experiment (Response.SATGraph.joint (pinBelief M a) (fun _ => fresh))
      (jointOfferKernel K) (fun x o => f a o x)).symm.trans ?_
    rw [avg_joint]
    rfl
  · apply congrArg (avg M.base)
    funext w
    rw [Probe.swap]
    apply congrArg (avg fresh)
    funext v
    rw [Probe.swap]

#print axioms generate_offer
end Response.ERLower.Macro

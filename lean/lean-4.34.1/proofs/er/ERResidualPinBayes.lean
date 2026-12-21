module

public import ERReportPinnedPhysical
public import ERReportPaidPair
@[expose] public section

/-! Swap the hidden-first sampling of actual pins for the observation
marginal and its own posterior, with no support condition. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

open Response.ER.Pins

theorem reverse_experiment {W O : Type} [Fintype W] [Fintype O]
    (p : Probe.Law W) (K : W → Probe.Law O) (f : W → O → ℝ) :
    avg p (fun w => avg (K w) (f w)) =
     avg (mix p K) (fun o => avg (Response.SATGraph.posterior p K o) (fun w => f w o)) := by
  conv_rhs =>
    unfold avg
  simp_rw [show ∀ o, (mix p K).w o * (∑ w, (Response.SATGraph.posterior p K o).w w * f w o) =
    avg p (fun w => (K w).w o * f w o) from fun o => posterior_avg p K o (fun w => f w o)]
  unfold avg
  rw [Finset.sum_comm]
  simp only [mul_sum]

theorem pin_bayes {A I S L W U V : Type} [Fintype A] [Fintype S]
    [Fintype W] [Fintype U] [Fintype V] [Nonempty S] [Nonempty A] {rev : A → A} {h : ℕ}
    (M : SingleWindowData rev I S L W U V h) (T : ℕ) [NeZero T]
    (f : W → ActualPins T S A → ℝ) :
    avg M.base (fun w => avg (stacked (uniform (Fin T))
      (fun t => pins (uniform (S × A)) M.window.query t.val w)) (f w)) =
      avg (pinHistory M T) (fun a => avg (pinBelief M a) (fun w => f w a)) := by
  simp only [pinHistory,avg_stacked]
  rw [Probe.swap]
  apply congrArg (avg (uniform (Fin T)))
  funext t
  exact reverse_experiment M.base (pins (uniform (S × A)) M.window.query t.val)
    (fun w v => f w ⟨t,v⟩)

#print axioms pin_bayes
end Response.ERLower.Macro

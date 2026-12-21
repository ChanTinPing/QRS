module

public import TrueFourCycleIndependentOffShortOriginalRowReadout
public import TrueFourCycleIndependentOffShortGuardedFieldPayment
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- All three named residuals live on the same true host at index i.
The finite negative-kernel telescoping residual costs the sum of
their stopped first moments, never a separately stopped law. -/
theorem off_short_stopped_three_root_debts
    (N i : ℕ) (good : ℕ→Graph→Prop)
    (actual compatible relaxed infinite finite : Graph→Edge→ℝ)
    (r₁ r₂ r₃ : ℝ)
    (h₁ : guardedHostMean (physicalCompleteOffers N) good (fun G=>
      ∑ e∈G.toFinset,|actual G e-compatible G e|) i 0 (physicalCompleteGraph N)≤r₁)
    (h₂ : guardedHostMean (physicalCompleteOffers N) good (fun G=>
      ∑ e∈G.toFinset,|compatible G e-relaxed G e|) i 0 (physicalCompleteGraph N)≤r₂)
    (h₃ : guardedHostMean (physicalCompleteOffers N) good (fun G=>
      ∑ e∈G.toFinset,|infinite G e-finite G e|) i 0 (physicalCompleteGraph N)≤r₃) :
    guardedHostMean (physicalCompleteOffers N) good (fun G=>
      ∑ e∈G.toFinset, |(actual G e-compatible G e)+(compatible G e-relaxed G e)+
        (infinite G e-finite G e)|) i 0 (physicalCompleteGraph N)≤r₁+r₂+r₃ := by
  let F (G : Graph) := ∑ e∈G.toFinset,|actual G e-compatible G e|
  let H (G : Graph) := ∑ e∈G.toFinset,|compatible G e-relaxed G e|
  let K (G : Graph) := ∑ e∈G.toFinset,|infinite G e-finite G e|
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good
    _ (fun G=>F G+H G+K G) 0 i (physicalCompleteGraph N) (fun G _=>?_)).trans ?_
  · simp only [F,H,K,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _=>off_short_rootwise_three_debts_abs
      (actual G e) (compatible G e) (relaxed G e) (infinite G e) (finite G e)
  · rw [degree_gate_guarded_mean_add,degree_gate_guarded_mean_add]
    exact add_le_add (add_le_add h₁ h₂) h₃

end
end JSP960.TrueFourCycle

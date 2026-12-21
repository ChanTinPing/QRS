module

public import ERResidualMove
public import ERReportSharedPaid
@[expose] public section

/-! Charge the multiplier on the very same pin and attachment as
the new free-port posterior. No lower bound on report atoms. -/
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
  [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype O] [Fintype F]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)
  (fresh : Probe.Law F) (K : W → F → Probe.Law O)

def jointGap (T : ℕ) [NeZero T] (g : C(Channel A,ℝ)) :=
  avg (actualJointPinnedOffer M fresh K T) fun a =>
    let q := pinBelief M a.1
    |g (uncentered M q) - g (uncentered M
      (push (Response.SATGraph.posterior (Response.SATGraph.joint q (fun _ => fresh))
        (jointOfferKernel K) a.2) Prod.fst))|

omit [Fintype L] in
theorem jointGap_eq (T : ℕ) [NeZero T] (g : C(Channel A,ℝ)) :
    jointGap M fresh K T g = paidGap M (paidSharedCore fresh K) T g := by
  unfold jointGap actualJointPinnedOffer paidGap
  rw [avg_stacked]
  apply congrArg (avg (pinHistory M T))
  funext a
  let q := pinBelief M a
  have em := common_offer_location_old q fresh K
  rw [em]
  let out := mix q (paidSharedCore fresh K)
  change avg out _ = avg out _
  unfold avg
  apply Finset.sum_congr rfl
  intro o _
  obtain hzero|hpos := (out.nonneg o).eq_or_lt
  · rw [← hzero,zero_mul,zero_mul]
  · have same : push (Response.SATGraph.posterior (Response.SATGraph.joint q (fun _ => fresh))
        (jointOfferKernel K) o) Prod.fst =
        Response.SATGraph.posterior q (paidSharedCore fresh K) o :=
      common_offer_old_posterior q fresh K o (by rwa [em])
    dsimp only
    rw [same]

#print axioms jointGap_eq
end Response.ERLower.Macro

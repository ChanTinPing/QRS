module

public import ERReportOldPoolPaid
public import ERReportCommonOffer
@[expose] public section

/-! The paid old pre/post read can be taken on exactly the same
indexed attachment report as the fresh free-port posterior. -/
open scoped Classical BigOperators BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A I S L W U V F O : Type} {rev : A → A} {h : ℕ}
  [Fintype A] [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype F] [Fintype O]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h) (p : Probe.Law A)
  {ρ p₀ : ℝ} (near : M.RelativeStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)
  (fresh : Probe.Law F) (K : W → F → Probe.Law O)
  (ν : Probe.Law O) {C : ℝ} (hC : 0 < C)
  (hν : ∀ o, 0 < ν.w o) (hK : ∀ o x, (SATGraph.mix fresh (K x)).w o ≤ ν.w o*C)

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

def paidSharedCore : W → Probe.Law O := fun x => SATGraph.mix fresh (K x)

def actualJointPinnedOffer (T : ℕ) [NeZero T] : Probe.Law (Σ _:ActualPins T S A, O) :=
  stacked (pinHistory M T) (fun a =>
    SATGraph.mix (SATGraph.joint (pinBelief M a) (fun _ => fresh)) (jointOfferKernel K))

def actualJointOldRead (T : ℕ) (a : Σ _:ActualPins T S A, O) : Channel A × Channel A :=
  let q := pinBelief M a.1
  (physicalChannel M p near hρ h₀ hp₀ q,
    physicalChannel M p near hρ h₀ hp₀
      (push (SATGraph.posterior (SATGraph.joint q (fun _ => fresh)) (jointOfferKernel K) a.2) Prod.fst))

/-- Exact finite integral of the old pre/post pair via one true
fresh+old+attachment report. The typed fresh side is the other
projection `common_offer_fresh_posterior` on the same observations. -/
theorem actual_paired_read_from_shared_joint (T : ℕ) [NeZero T] (f : Channel A × Channel A → ℝ) :
    (∫ x, f x
      ∂(actualPaidPair M p near hρ h₀ hp₀ (paidSharedCore fresh K) ν hC hν hK T).val) =
    avg (actualJointPinnedOffer M fresh K T)
      (fun a => f (actualJointOldRead M p near hρ h₀ hp₀ fresh K T a)) := by
  unfold actualPaidPair actualJointPinnedOffer
  rw [atoms_read,avg_stacked,avg_stacked]
  apply congrArg (avg (pinHistory M T))
  funext a
  let q := pinBelief M a
  have em := common_offer_location_old q fresh K
  rw [em]
  let out := SATGraph.mix q (paidSharedCore fresh K)
  change avg out _ = avg out _
  unfold avg
  apply Finset.sum_congr rfl
  intro o _
  obtain hzero|hpos := (out.nonneg o).eq_or_lt
  · rw [← hzero,zero_mul,zero_mul]
  · apply congrArg (fun z => out.w o * f (physicalChannel M p near hρ h₀ hp₀ q,z))
    have same : push (SATGraph.posterior (SATGraph.joint q (fun _ => fresh)) (jointOfferKernel K) o) Prod.fst =
        SATGraph.posterior q (paidSharedCore fresh K) o :=
      common_offer_old_posterior q fresh K o (by rwa [em])
    have paid := paid_relative_is_real_posterior q (paidSharedCore fresh K) ν hC hν hK o
    rw [paid,← same]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_paired_read_from_shared_joint

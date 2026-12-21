module

public import ERReportPaid
public import ERReportHistory
@[expose] public section

/-! Construct the actual joint pin-history/offer law used when carrying
a continuous multiplier. Both posterior measures are read on the same
finite physical addresses, not samples taken independently. -/
open scoped Classical BigOperators BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A I S L W U V O : Type} {rev : A → A} {h : ℕ}
  [Fintype A] [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype O]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h) (p : Probe.Law A)
  {ρ p₀ : ℝ} (near : M.RelativeStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

variable (K : W → Probe.Law O) (ν : Probe.Law O) {C : ℝ}
    (hC : 0 < C) (hν : ∀ o, 0 < ν.w o) (hK : ∀ o w, (K w).w o ≤ ν.w o * C)

def pinBelief {T : ℕ} (a : ActualPins T S A) : Probe.Law W :=
  Response.SATGraph.posterior M.base (pins (uniform (S × A)) M.window.query a.1.val) a.2

def actualPaidPair (T : ℕ) [NeZero T] : ProbabilityMeasure (Channel A × Channel A) :=
  let Q := stacked (pinHistory M T) (fun a => mix (pinBelief M a) K)
  let V := fun a : Σ _a : ActualPins T S A, O =>
    (physicalChannel M p near hρ h₀ hp₀ (pinBelief M a.1),
      physicalChannel M p near hρ h₀ hp₀
        (after (pinBelief M a.1) (relativeQuery K ν hC hν hK a.2)))
  ⟨atoms Q V, atoms_probability _ _⟩

theorem actualPaidPair_read (T : ℕ) [NeZero T] (f : Channel A × Channel A → ℝ) :
    ∫ x, f x ∂(actualPaidPair M p near hρ h₀ hp₀ K ν hC hν hK T).val =
      (T : ℝ)⁻¹ * scan (uniform (S × A)) M.window.query
        (fun q => avg (mix q K) (fun o =>
          f (physicalChannel M p near hρ h₀ hp₀ q,
            physicalChannel M p near hρ h₀ hp₀ (after q (relativeQuery K ν hC hν hK o))))) T M.base := by
  unfold actualPaidPair
  rw [atoms_read, avg_stacked, pinHistory, avg_stacked]
  let F := fun q : Probe.Law W => avg (mix q K) (fun o =>
      f (physicalChannel M p near hρ h₀ hp₀ q,
        physicalChannel M p near hρ h₀ hp₀ (after q (relativeQuery K ν hC hν hK o))))
  change avg (uniform (Fin T)) (fun t =>
    informed M.base (pins (uniform (S × A)) M.window.query t.val) F) = _
  rw [← scan_transcripts]
  simp only [avg, uniform, Fintype.card_fin, ← mul_sum]
  exact congrArg (fun u => (T : ℝ)⁻¹ * u) (Fin.sum_univ_eq_sum_range (fun t : ℕ =>
    informed M.base (pins (uniform (S × A)) M.window.query t) F) T)

theorem actualPaidPair_moment_drift (j : A →₀ ℕ) (T : ℕ) [NeZero T] :
    ∫ x, |momentRead j x.1 - momentRead j x.2|
      ∂(actualPaidPair M p near hρ h₀ hp₀ K ν hC hν hK T).val ≤
      testSize j * (Fintype.card A * (C * Real.sqrt (Real.sqrt
        (((Fintype.card (S × A) : ℝ) / Fintype.card I) / T))) +
        Fintype.card A * (2 * (ρ / (ρ + p₀)))) := by
  rw [actualPaidPair_read]
  have ht := normalized_paidMoment_bound M p near hρ h₀ hp₀ K ν hC hν hK j T (NeZero.pos _)
  rw [div_eq_mul_inv,mul_comm] at ht
  exact ht

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actualPaidPair_read
#print axioms Response.ERLower.ReportFixed.actualPaidPair_moment_drift

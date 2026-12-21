module

public import ERReportStageSplice
public import ERReportOldBand
@[expose] public section

/-! The added old-only guard is paid on the actual shortened
reattachment kernel, not on its original long prefix or a different
retained graph. The buffer guard and this guard are separate charges. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {Z Y A S O : Type} [Fintype Z] [Fintype A] [Fintype S] [Fintype O]
    {rev : A → A} {n h H t : ℕ}
    (B : SingleStage rev Z Y S (n+t) h H) (R : Finset S) (r : S) (hr : r ∈ R)
    (emit : (z : Z) → Pairing rev (B.words z) → Probe.Law O)
    (fallback : Z → Counts (RequestOrbit rev) → Probe.Law O)

def trueShortReattachKernel (x : Z × (Fin n → A)) : Probe.Law O :=
  reattachedLaw B.hr (actualStageStock B R r x.1)
    (fun c P => emit x.1 (restoreActualPairing R r hr (actualStageStock B R r x.1 c) P))
    (fallback x.1) (requestCensus rev x.2)

theorem reattachedStage_from_short_prefix :
    reattachedStage B R r hr emit fallback =
      SATGraph.mix (prefixLaw B.q B.requests n) (trueShortReattachKernel B R r hr emit fallback) := by
  apply law_ext
  intro F
  simp only [reattachedStage,SATGraph.avg_mix,prefixLaw,avg_push]
  rfl

set_option maxHeartbeats 700000 in
theorem short_reattach_guard_cost (a : ℝ) :
    let q := prefixLaw B.q B.requests n
    let guard := oldBandEvent (rev:=rev) R B.words B.requests a
    posteriorL1 (reattachedStage B R r hr emit fallback)
      (SATGraph.mix (after q (keep guard)) (trueShortReattachKernel B R r hr emit fallback)) ≤
    2 * bad q guard := by
  dsimp only
  rw [reattachedStage_from_short_prefix]
  have p := emission_drop_guard (prefixLaw B.q B.requests n)
    (oldBandEvent (rev:=rev) R B.words B.requests a) (trueShortReattachKernel B R r hr emit fallback)
  simpa only [posteriorL1,abs_sub_comm] using p

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.reattachedStage_from_short_prefix
#print axioms Response.ERLower.ReportFixed.short_reattach_guard_cost

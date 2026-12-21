module

public import ERReportOrbitPrefix
public import ERShorter
@[expose] public section
/-! The actual buffered and shortened source guards see demand counts,
not orientations or the ordering of the requests. -/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Profile
open Response.SATGraph hiding Slots
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} {k n l m h : ℕ}
  {hd : 0 < d} {stars : Stars l A k} {rev : A → A} {r : ℝ}

theorem buffer_event_census (b : Buffer hd stars rev n m h r)
    (z : Input l A k n) (a a' : Fin m → A) (e : requestCensus rev a = requestCensus rev a') :
    b.trial.event (z,a) ↔ b.trial.event (z,a') := by
  have demands : Pairing.demand rev (Pairing.asks rev a) =
      Pairing.demand rev (Pairing.asks rev a') := by
    funext s
    have h := congrArg (fun c => orbitDemand rev c s) e
    simpa only [requestCensus,orbitDemand_actual_list rev b.invol] using h
  change bands hd stars rev r (z,a) ↔ bands hd stars rev r (z,a')
  simp only [bands]
  apply and_congr Iff.rfl
  unfold demandOK
  rw [demands]

theorem shorter_expect_only_census (b : Buffer hd stars rev n m h r) (hm : B l < m)
    (F : (z : Input l A k n) → Pairing rev (labels z) → ℝ) :
    let stage := (b.shorter hm).trial
    avg stage.original (fun x => F (stage.raw x) (stage.state x)) =
      avg (select _ _ (census_positive stage (buffer_event_census (b.shorter hm)))) (fun x =>
        avg (Probe.uniform (censusInjection stage x)) (fun d => F x.val.1 (sewBlank stage.hr d))) :=
  original_expect_only_census (b.shorter hm).trial (buffer_event_census (b.shorter hm)) F

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.shorter_expect_only_census

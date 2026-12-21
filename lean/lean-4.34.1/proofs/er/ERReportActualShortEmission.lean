module

public import ERReportActualPrefixJoin
@[expose] public section

/-! The guarded short reattached target emits from the literal
old SingleStage's original matching draw, not just a separate
per-prefix old marginal. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S O : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype O]
    {rev : A → A} {n t h H : ℕ} (B : SingleStage rev Z Y S (n+t) h H)
    (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    (T : Z → Prop) (a : ℝ) (hH : 0 < H)
    (safe : bad (prefixLaw (after B.q (keep T)) B.requests n)
      (oldBandEvent (rev:=rev) R B.words B.requests a) < 1)
    (fit : ∀ x : Z × (Fin n → A), oldBandEvent (rev:=rev) R B.words B.requests a x →
      ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (B.words x.1)) s)
    (emit : (z : Z) → Pairing rev (B.words z) → Probe.Law O)
    (fallback : Z → Counts (RequestOrbit rev) → Probe.Law O)

set_option maxHeartbeats 950000 in
def actualOldUniformContinuation (z : ActualShortOldPrefix B R r hr e T a hH safe fit)
    (P : Pairing rev (keptWord R (B.words z.val.1)) ) : Probe.Law O :=
  let w := keptWord R (B.words z.val.1)
  let u := attachedWord R r (B.words z.val.1)
  let c := requestCensus rev z.val.2
  let stk := actualStageStock B R r z.val.1 c
  if eq : P.stock = (fun s => demand rev u s + stk s) then
    let Q : Pool rev w (fun s => demand rev u s + stk s) := ⟨P,eq⟩
    haveI := (Q.val.has_attachment u).mpr (fun s => by rw [Q.property]; exact Nat.le_add_right _ _)
    SATGraph.mix (Probe.uniform (Attachment Q.val u)) (fun att =>
      emit z.val.1 (restoreActualPairing R r hr stk (poolEquiv B.hr w u stk ⟨Q,att⟩)))
  else fallback z.val.1 c

set_option maxHeartbeats 1500000 in
theorem actual_guarded_target_from_short_stage
    (hroom : ∀ z : ActualShortOldPrefix B R r hr e T a hH safe fit, ∀ s,
      orbitDemand rev (requestCensus rev z.val.2) s +
        demand rev (attachedWord R r (B.words z.val.1)) s ≤ slotCount (keptWord R (B.words z.val.1)) s) :
    let Q := trueShortOldStage B R r hr e T a hH safe fit
    let S := prefixLaw (after B.q (keep T)) B.requests n
    let guard := oldBandEvent (rev:=rev) R B.words B.requests a
    SATGraph.mix (after S (keep guard)) (trueShortReattachKernel B R r hr emit fallback) =
      SATGraph.mix Q.original
        (fun x => actualOldUniformContinuation B R r hr e T a hH safe fit emit fallback x.1 (Q.state x)) := by
  let Q := trueShortOldStage B R r hr e T a hH safe fit
  let pre := prefixLaw (after B.q (keep T)) B.requests n
  let E := oldBandEvent (n:=n) (rev:=rev) R B.words B.requests a
  apply law_ext
  intro F
  rw [SATGraph.avg_mix,SATGraph.avg_mix]
  let L (z : ActualShortOldPrefix B R r hr e T a hH safe fit)
      (P : Pairing rev (keptWord R (B.words z.val.1))) :=
    avg (actualOldUniformContinuation B R r hr e T a hH safe fit emit fallback z P) F
  have target := old_stage_original_write_actual B R r hr e T a hH safe fit L
  change avg (after pre (keep E)) (fun z => avg (trueShortReattachKernel B R r hr emit fallback z) F) =
    avg Q.original (fun x => L x.1 (Q.state x))
  rw [target,← avg_select safe]
  apply congrArg (avg (select pre E safe))
  funext z
  rw [guarded_short_prefix_rejoins B R r hr e T a hH safe fit emit fallback z (hroom z) F]
  let _ : Nonempty (ActualOldUniformPool B R r hr e T a hH safe fit z) :=
    actualOldUniformPool_nonempty B R r hr e T a hH safe fit z
  apply congrArg (avg (Probe.uniform (ActualOldUniformPool B R r hr e T a hH safe fit z)))
  funext P
  let w := keptWord R (B.words z.val.1)
  let u := attachedWord R r (B.words z.val.1)
  let c := requestCensus rev z.val.2
  let stk := actualStageStock B R r z.val.1 c
  have he : (fun s => demand rev u s + stk s) = preCutStock w c := exact_pre_stock w u c (hroom z)
  have hp : P.val.stock = (fun s => demand rev u s + stk s) := P.property.trans he.symm
  unfold L actualOldUniformContinuation
  rw [dite_eq_left hp,SATGraph.avg_mix]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_guarded_target_from_short_stage

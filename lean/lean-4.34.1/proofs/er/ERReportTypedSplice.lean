module

public import ERReportBufferSplice
public import ERReportStageVisible
@[expose] public section

/-! Actual D2 after fixing the public nominated macro type. Only the
unconditional good-band failure pays the fixed type rate. The much
rarer hole nomination still has a relative charge independent of H/M. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A O : Type} [Fintype A] [Fintype O]
    {d : ℝ} {l k j n t H : ℕ} {hd : 0 < d} {stars : Stars l A k}
    {rev : A → A} {a : ℝ}
    (b : Buffer hd stars rev j (n+t) H a) (T : Input l A k j → Prop)

theorem typed_buffer_bad (hT : 0 < prob b.trial.q (keep T)) :
    bad (prefixLaw (after b.trial.q (keep T)) b.trial.requests (n+t)) b.trial.event ≤
      exposure A l j (n+t) a / prob b.trial.q (keep T) := by
  rw [original_prefix_condition,
    ← original_prefix_type_prob (m := n+t) b.trial.q b.trial.requests T]
  have h := typed_prefix_guard_loss (prefixLaw b.trial.q b.trial.requests (n+t))
    (fun x => T x.1) b.trial.event
    (by rw [original_prefix_type_prob]; exact hT)
  have rare := bands_bad hd stars rev b.invol b.sym b.blocks b.requests b.radius
  exact h.trans (div_le_div_of_nonneg_right rare (Pins.mem _ _).1)

theorem typed_buffer_safe (hT : 0 < prob b.trial.q (keep T))
    (hRare : exposure A l j (n+t) a < prob b.trial.q (keep T)) :
    bad (prefixLaw (after b.trial.q (keep T)) b.trial.requests (n+t)) b.trial.event < 1 :=
  (typed_buffer_bad b T hT).trans_lt ((div_lt_iff₀ hT).2 (by simpa only [one_mul] using hRare))

def typedBufferStage (hT : 0 < prob b.trial.q (keep T))
    (hRare : exposure A l j (n+t) a < prob b.trial.q (keep T)) :=
  fixedVisibleStage b.trial T (typed_buffer_safe b T hT hRare)

set_option maxHeartbeats 800000 in
/-- The source is the original physical stage conditioned first on the
specified public type, then on the actual root/outward event. The target
has the **same public-type conditioned** tape prior and independent iid
shorter requests. The arbitrary law emission can retain true hidden
words, original addresses, public labels and any joint pin read. -/
theorem typed_buffer_stage_orbit_splice
    (R : Finset (Response.ER.Profile.Slots (j*B l))) (r : Response.ER.Profile.Slots (j*B l))
    (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    (emit : (z : Input l A k j) → Pairing rev (b.trial.words z) → Probe.Law O)
    (fallback : Input l A k j → Counts (RequestOrbit rev) → Probe.Law O)
    {p₀ L : ℝ} (hH : 0 < H) (hp : 0 < p₀) (hL : 0 < L)
    (hp₀ : ∀ a, p₀ ≤ (Macro.marginal hd stars).w a)
    (hslot : L+1+a ≤ ((2*(j*B l):ℕ):ℝ)*p₀)
    (hdemand : 2*(t:ℝ)+a ≤ ((2*(n+t):ℕ):ℝ)*p₀)
    (hη : reportSlotTol l j a < p₀)
    (hsmall : reportBufferEps l j H t a p₀ L ≤ 1/2)
    (hT : 0 < prob b.trial.q (keep T))
    (hRare : exposure A l j (n+t) a < prob b.trial.q (keep T)) :
    posteriorL1 (SATGraph.mix (after (after b.trial.original (keep (fun x => T (b.trial.raw x))))
        (keep (stageRootEvent b.trial R r))) (fun x => emit (b.trial.raw x) (b.trial.state x)))
      (reattachedStage (typedBufferStage b T hT hRare) R r hr emit fallback) ≤
      4*reportBufferEps l j H t a p₀ L +
        2*(exposure A l j (n+t) a / prob b.trial.q (keep T)) + (t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀) := by
  let S := typedBufferStage b T hT hRare
  have eq : S.original = after b.trial.original (keep (fun x => T (b.trial.raw x))) :=
    fixedVisibleStage_original b.trial T hT _
  rw [← eq]
  obtain ⟨hb, demand, hc, hε, hrel⟩ :=
    buffer_splice_parameters b R r hr e hH hL hp₀ hslot hdemand hη
  have formal := actual_stage_orbit_splice S R r hr e emit fallback hb demand hc hε hsmall hrel hp hp₀
  refine formal.trans ?_
  have rare := typed_buffer_bad b T hT
  change bad (prefixLaw S.q S.requests (n+t)) S.event ≤ _ at rare
  linarith only [rare]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.typed_buffer_stage_orbit_splice

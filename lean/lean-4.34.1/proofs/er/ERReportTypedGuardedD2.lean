module

public import ERReportTypedNamed
public import ERReportGuardedReattach
@[expose] public section

/-! The actual original named root is compared to the genuine shortened
reattachment with its *old-only* guard. Both exceptional bands pay only
after correct root normalization, and the emitted law is whole. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.Observation
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A O : Type} [Fintype A] [Fintype O]
    {d : ℝ} {l k j n t H : ℕ} {hd : 0 < d} {stars : Stars l A k}
    {rev : A → A} {a : ℝ}
    (b : Buffer hd stars rev j (n+t) H a) (T : Input l A k j → Prop)

set_option maxHeartbeats 1200000 in
theorem typed_named_hole_guarded_target_L1
    (R : Finset (Slots (j*B l))) (r : Slots (j*B l))
    (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    (E F : (z : Input l A k j) → Pairing rev (b.trial.words z) → Probe.Law O)
    (fallback : Input l A k j → Counts (RequestOrbit rev) → Probe.Law O)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (same : ∀ z P, posteriorL1 (E z P) (F z P) ≤ ζ)
    {p₀ L : ℝ} (hH : 0 < H) (hp : 0 < p₀) (hL : 0 < L)
    (hp₀ : ∀ a, p₀ ≤ (Macro.marginal hd stars).w a)
    (hslot : L+1+a ≤ ((2*(j*B l):ℕ):ℝ)*p₀)
    (hdemand : 2*(t:ℝ)+a ≤ ((2*(n+t):ℕ):ℝ)*p₀)
    (hη : reportSlotTol l j a < p₀)
    (hsmall : reportBufferEps l j H t a p₀ L ≤ 1/2)
    (hT : 0 < prob b.trial.q (keep T))
    (hRare : exposure A l j (n+t) a < prob b.trial.q (keep T)) :
    let S := typedBufferStage b T hT hRare
    let q := prefixLaw S.q S.requests n
    let guard := oldBandEvent (rev:=rev) R S.words S.requests (a+(t+1:ℕ))
    posteriorL1 (SATGraph.mix (after (after b.trial.original (keep (fun x => T (b.trial.raw x))))
        (keep (stageNamedHole b.trial r)))
      (fun x => E (b.trial.raw x) (b.trial.state x)))
      (SATGraph.mix (after q (keep guard)) (trueShortReattachKernel S R r hr F fallback)) ≤
      4*reportBufferEps l j H t a p₀ L +
        2*(exposure A l j (n+t) a / prob b.trial.q (keep T)) + (t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀) +
        ζ + 2 * (((reportRemainderTol H a+reportSlotTol l j a)/(p₀-reportSlotTol l j a)+
          reportBufferEps l j H t a p₀ L)/(1-(reportRemainderTol H a+reportSlotTol l j a)/(p₀-reportSlotTol l j a))) +
        2 * bad q guard := by
  have first := typed_named_hole_emission_L1 b T R r hr e E F fallback hζ same hH hp hL hp₀
    hslot hdemand hη hsmall hT hRare
  have last := short_reattach_guard_cost (typedBufferStage b T hT hRare) R r hr F fallback (a+(t+1:ℕ))
  exact (lawL1_triangle _ _ _).trans (add_le_add first last)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.typed_named_hole_guarded_target_L1

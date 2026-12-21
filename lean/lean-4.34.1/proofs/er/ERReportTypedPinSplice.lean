module

public import ERReportPinnedPhysical
@[expose] public section

open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

section SameEmission
variable {S A Z Y O : Type} [Fintype S] [Fintype A] [Fintype Z] [Fintype O]
  {rev : A → A} {n h H t : ℕ}
  (B : SingleStage rev Z Y S (n+t) h H)

theorem reattached_emission_L1
    (R : Finset S) (r : S) (hr : r ∈ R)
    (E F : (z : Z) → Pairing rev (B.words z) → Probe.Law O)
    (fallback : Z → Counts (RequestOrbit rev) → Probe.Law O)
    {δ : ℝ} (hδ : 0 ≤ δ) (same : ∀ z P, posteriorL1 (E z P) (F z P) ≤ δ) :
    posteriorL1 (reattachedStage B R r hr E fallback) (reattachedStage B R r hr F fallback) ≤ δ := by
  have l {X : Type} [Fintype X] (q : Probe.Law X) (U V : X → Probe.Law O)
      (H : ∀ x, posteriorL1 (U x) (V x) ≤ δ) :
      posteriorL1 (SATGraph.mix q U) (SATGraph.mix q V) ≤ δ :=
    (lawL1_same_prefix q _ _).trans ((Probe.mono q H).trans_eq (avg_const _ _))
  unfold reattachedStage
  apply l
  intro z
  apply l
  intro requests
  let c := requestCensus rev requests
  let W := Pool rev (keptWord R (B.words z))
    (fun a => demand rev (attachedWord R r (B.words z)) a + actualStageStock B R r z c a)
  by_cases hgood : Nonempty W
  · have hgood' : Nonempty (Pool rev (keptWord R (B.words z))
        (fun a => demand rev (attachedWord R r (B.words z)) a +
          actualStageStock B R r z (requestCensus rev requests) a)) := hgood
    simp only [reattachedLaw,dite_eq_left hgood']
    apply l
    intro Q
    apply l
    intro P
    exact same z _
  · have hbad : ¬Nonempty (Pool rev (keptWord R (B.words z))
        (fun a => demand rev (attachedWord R r (B.words z)) a +
          actualStageStock B R r z (requestCensus rev requests) a)) := hgood
    simpa [reattachedLaw,hbad,posteriorL1] using hδ

end SameEmission

variable {A O : Type} [Fintype A] [Fintype O]
    {d : ℝ} {l k j n t H : ℕ} {hd : 0 < d} {stars : Stars l A k}
    {rev : A → A} {a : ℝ}
    (b : Buffer hd stars rev j (n+t) H a) (T : Input l A k j → Prop)


set_option maxHeartbeats 800000 in
/-- The completed typed finite joint splice allows a pointwise emission
replacement on its reattached physical output. For literal pin histories
this premise is exactly `actual_old_pin_emission` with the real budget
`2*Depth*|R|/M`. -/
theorem typed_buffer_emission_pair_L1
    (R : Finset (Response.ER.Profile.Slots (j*B l)))
    (r : Response.ER.Profile.Slots (j*B l))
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
    posteriorL1 (SATGraph.mix (after (after b.trial.original (keep (fun x => T (b.trial.raw x))))
        (keep (stageRootEvent b.trial R r)))
      (fun x => E (b.trial.raw x) (b.trial.state x)))
      (reattachedStage (typedBufferStage b T hT hRare) R r hr
        F fallback) ≤
      4*reportBufferEps l j H t a p₀ L +
        2*(exposure A l j (n+t) a / prob b.trial.q (keep T)) + (t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀) +
        ζ := by
  let S := typedBufferStage b T hT hRare
  have a := typed_buffer_stage_orbit_splice b T R r hr e E fallback hH hp hL hp₀ hslot hdemand
    hη hsmall hT hRare
  have p := reattached_emission_L1 S R r hr E F fallback hζ same
  exact (lawL1_triangle _ (reattachedStage S R r hr E fallback) _).trans (add_le_add a p)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.typed_buffer_emission_pair_L1

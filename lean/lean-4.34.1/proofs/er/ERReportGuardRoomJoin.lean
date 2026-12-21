module

public import ERReportActualShortEmission
public import ERReportOldBand
@[expose] public section

/-! The same old-only stock guard gives both the literal short stage's
fit and the physical reattachment room. No second hidden shrinkage
or changed stock is needed for the exact short-stage re-emission. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S O : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype O]
    {rev : A → A} {n t h H : ℕ} (B : SingleStage rev Z Y S (n+t) h H)
    (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)

include hr e in
omit [Fintype O] in
theorem short_guard_physical_attachment_room {p₀ a : ℝ} (hH : 0 < H) (hp₀ : ∀ s, p₀ ≤ B.requests.w s)
    (slack : (t:ℝ)+2*a ≤ ((Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ))*p₀)
    (x : Z × (Fin n → A)) (hx : oldBandEvent (rev:=rev) R B.words B.requests a x) (s : A) :
    orbitDemand rev (requestCensus rev x.2) s +
      demand rev (attachedWord R r (B.words x.1)) s ≤ slotCount (keptWord R (B.words x.1)) s := by
  have physical := old_physical_card R r hr e
  have orig := B.size
  have size : 2*n ≤ Fintype.card (OldSlots R) := by omega
  have mass : 0 ≤ (Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast size)
  have lo := (abs_le.mp (hx.1 s)).1
  have hi := (abs_le.mp (hx.2 s)).2
  have prob := mul_le_mul_of_nonneg_left (hp₀ s) mass
  have low : (t:ℝ)+(orbitDemand rev (requestCensus rev x.2) s:ℝ) ≤
      (slotCount (keptWord R (B.words x.1)) s:ℝ) := by
    nlinarith only [lo,hi,prob,slack]
  have lease :
      demand rev (attachedWord R r (B.words x.1)) s ≤ t := by
    unfold demand
    exact (Fintype.card_subtype_le _).trans_eq
      ((Fintype.card_congr e).symm.trans (Fintype.card_fin t))
  have low' : t + orbitDemand rev (requestCensus rev x.2) s ≤
      slotCount (keptWord R (B.words x.1)) s := by exact_mod_cast low
  omega

variable (T : Z → Prop) {a p₀ : ℝ} (hH : 0 < H)
    (safe : bad (prefixLaw (after B.q (keep T)) B.requests n)
      (oldBandEvent (rev:=rev) R B.words B.requests a) < 1)

set_option maxHeartbeats 1100000 in
theorem actual_guarded_target_from_common_stock
    (hp₀ : ∀ s, p₀ ≤ B.requests.w s)
    (slack : (t:ℝ)+2*a ≤ ((Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ))*p₀)
    (E : (z : Z) → Pairing rev (B.words z) → Probe.Law O)
    (fallback : Z → Counts (RequestOrbit rev) → Probe.Law O) :
    let fit := fun (x : Z × (Fin n → A))
      (hx : oldBandEvent (rev:=rev) R B.words B.requests a x) (s : A) =>
      (Nat.le_add_right (orbitDemand rev (requestCensus rev x.2) s)
        (demand rev (attachedWord R r (B.words x.1)) s)).trans
        (short_guard_physical_attachment_room B R r hr e hH hp₀ slack x hx s)
    let Q := trueShortOldStage B R r hr e T a hH safe fit
    let q := prefixLaw (after B.q (keep T)) B.requests n
    let guard := oldBandEvent (rev:=rev) R B.words B.requests a
    SATGraph.mix (after q (keep guard)) (trueShortReattachKernel B R r hr E fallback) =
      SATGraph.mix Q.original
       (fun x => actualOldUniformContinuation B R r hr e T a hH safe fit E fallback x.1 (Q.state x)) := by
  exact actual_guarded_target_from_short_stage B R r hr e T a hH safe _ E fallback
    (fun x => short_guard_physical_attachment_room B R r hr e hH hp₀ slack x.val x.property)

end Response.ERLower.ReportFixed
#print axioms Response.ERLower.ReportFixed.short_guard_physical_attachment_room
#print axioms Response.ERLower.ReportFixed.actual_guarded_target_from_common_stock

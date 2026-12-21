module

public import ERReportOldBandRelative
public import ERReportStageVisible
@[expose] public section

/-! The physical pre-stage used by D3/D4 is an actual SingleStage on the
original kept addresses. Its tape prior is the fixed public-type prior,
and its guard tests only old letters and the genuinely shorter requests. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
    {rev : A → A} {n t h H : ℕ} (B : SingleStage rev Z Y S (n+t) h H)
    (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    (T : Z → Prop) (a : ℝ)

def trueShortOldStage (hH : 0 < H)
    (safe : bad (prefixLaw (after B.q (keep T)) B.requests n)
      (oldBandEvent (rev:=rev) R B.words B.requests a) < 1)
    (fit : ∀ x : Z × (Fin n → A), oldBandEvent (rev:=rev) R B.words B.requests a x →
      ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (B.words x.1)) s) :
    SingleStage rev Z Y (OldSlots R) n 0 (H+t-1) where
  hr := B.hr
  q := after B.q (keep T)
  requests := B.requests
  words z := keptWord R (B.words z)
  label := B.label
  event := oldBandEvent (rev:=rev) R B.words B.requests a
  positive := safe
  size := by
    have p := old_physical_card R r hr e
    have q := B.size
    omega
  buffer := by
    intro x hv s
    rw [add_zero,all_slots_blank,← orbitDemand_actual_list rev B.hr x.2]
    exact fit x hv s

variable (hH : 0 < H)
    (safe : bad (prefixLaw (after B.q (keep T)) B.requests n)
      (oldBandEvent (rev:=rev) R B.words B.requests a) < 1)
    (fit : ∀ x : Z × (Fin n → A), oldBandEvent (rev:=rev) R B.words B.requests a x →
      ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (B.words x.1)) s)

theorem old_stage_state_stock (x : (trueShortOldStage B R r hr e T a hH safe fit).Hidden) :
    ((trueShortOldStage B R r hr e T a hH safe fit).state x).stock =
      preCutStock (keptWord R (B.words x.1.val.1)) (requestCensus rev x.1.val.2) := by
  let S := trueShortOldStage B R r hr e T a hH safe fit
  funext s
  have z := (Pairing.blank rev (S.words x.1.val.1)).sew_stock x.2 B.hr s
  change demand rev (asks rev x.1.val.2) s + (S.state x).stock s =
      (Pairing.blank rev (S.words x.1.val.1)).stock s at z
  rw [all_slots_blank,← orbitDemand_actual_list rev B.hr x.1.val.2] at z
  change orbitDemand rev (requestCensus rev x.1.val.2) s + (S.state x).stock s =
    slotCount (keptWord R (B.words x.1.val.1)) s at z
  change (S.state x).stock s = slotCount (keptWord R (B.words x.1.val.1)) s -
    orbitDemand rev (requestCensus rev x.1.val.2) s
  omega

theorem old_stage_common_room {L K : ℕ} {p₀ : ℝ} (h₀ : ∀ a, p₀ ≤ B.requests.w a)
    (slack : (L+K:ℕ)+2*a ≤ ((Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ))*p₀)
    (x : (trueShortOldStage B R r hr e T a hH safe fit).Hidden) (s : A) :
    L+K ≤ ((trueShortOldStage B R r hr e T a hH safe fit).state x).stock s := by
  let S := trueShortOldStage B R r hr e T a hH safe fit
  have hf : 2*n ≤ Fintype.card (OldSlots R) := Nat.le.intro S.size.symm
  rw [old_stage_state_stock B R r hr e T a hH safe fit x]
  exact old_band_common_room R B.words B.requests x.1.val L K x.1.property hf h₀ slack s

theorem old_stage_relative_stock [NeZero (H+t-1)] :
    (trueShortOldStage B R r hr e T a hH safe fit).NearStock B.requests
      (2*a/((H+t-1:ℕ):ℝ)) := by
  let S := trueShortOldStage B R r hr e T a hH safe fit
  intro x s
  have hn : 2*n < Fintype.card (OldSlots R) := by
    rw [S.size]
    exact Nat.lt_add_of_pos_right (NeZero.pos _)
  let Q : Pool rev (keptWord R (B.words x.1.val.1))
      (preCutStock (keptWord R (B.words x.1.val.1)) (requestCensus rev x.1.val.2)) :=
    ⟨S.state x, old_stage_state_stock B R r hr e T a hH safe fit x⟩
  have near := old_band_relative_stock R B.words B.requests B.hr x.1.val x.1.property
    (fit x.1.val x.1.property) hn Q s
  change |((S.state x).stock s:ℝ)/(Fintype.card {i : OldSlots R // (S.state x).Hole i}:ℝ)
      - B.requests.w s| ≤ _ at near
  rw [S.holes_correct x,S.size,Nat.add_sub_cancel_left] at near
  exact near

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.old_stage_state_stock
#print axioms Response.ERLower.ReportFixed.old_stage_common_room
#print axioms Response.ERLower.ReportFixed.old_stage_relative_stock

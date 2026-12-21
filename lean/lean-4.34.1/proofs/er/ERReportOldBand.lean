module

public import ERReportBeforeReattach
@[expose] public section

/-! A fresh-independent (old-only) guard reaches every actual
fresh word. This is at the shorter oriented request length, not a
second independently accepted sample of the original full tape. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S : Type} [Fintype A] [Fintype S] {rev : A → A}
  {t n : ℕ} (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)

include hr e in
theorem old_physical_card :
    Fintype.card S = Fintype.card (OldSlots R) + (t+1) := by
  have hc := Fintype.card_congr (splitPhysical R r hr)
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,← Fintype.card_congr e,Fintype.card_fin] at hc
  omega

include hr e in
theorem inherited_old_stockband (w : S → A) (p : Probe.Law A) {a : ℝ}
    (full : ∀ s, |(slotCount w s:ℝ) - (Fintype.card S:ℝ)*p.w s| ≤ a) :
    ∀ s, |(slotCount (keptWord R w) s:ℝ) - (Fintype.card (OldSlots R):ℝ)*p.w s| ≤ a+(t+1:ℕ) := by
  intro s
  have he := physical_stock_split R r hr w s
  have split : (slotCount w s:ℝ) = (slotCount (keptWord R w) s:ℝ) +
      ((slotCount (attachedWord R r w) s:ℝ)+(slotCount (nominatedWord r w) s:ℝ)) := by
    exact_mod_cast (he.trans (Nat.add_assoc _ _ _))
  have hcard : (Fintype.card S:ℝ) = (Fintype.card (OldSlots R):ℝ) + (t+1:ℕ) := by
    exact_mod_cast old_physical_card R r hr e
  have side (u : Type) [Fintype u] (v : u → A) :
      (slotCount v s:ℝ) ≤ (Fintype.card u:ℝ) := by
    exact_mod_cast Fintype.card_subtype_le (fun x => v x = s)
  have hf : (slotCount (attachedWord R r w) s:ℝ)+(slotCount (nominatedWord r w) s:ℝ) ≤ (t+1:ℕ) := by
    have h₁ := side (SiblingSlots R r) (attachedWord R r w)
    have h₂ := side Unit (nominatedWord r w)
    rw [← Fintype.card_congr e,Fintype.card_fin] at h₁
    rw [Fintype.card_unit] at h₂
    push_cast at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hq := p.nonneg s
  have hp : p.w s ≤ 1 :=
    (single_le_sum (fun a _ => p.nonneg a) (mem_univ s)).trans_eq p.total
  have hfull := abs_le.mp (full s)
  rw [hcard,split] at hfull
  have hfpos : 0 ≤ (slotCount (attachedWord R r w) s:ℝ)+(slotCount (nominatedWord r w) s:ℝ) := by positivity
  have hpL := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (t+1)) hq
  have hpU := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (t+1))
  exact abs_le.mpr ⟨by linarith only [hfull.1,hf,hpL],by
    linarith only [hfull.2,hfpos,hpU]⟩

variable {W : Type} [Fintype W] (words : W → S → A) (p : Probe.Law A)

def oldBandEvent (a : ℝ) (x : W × (Fin n → A)) : Prop :=
  (∀ s, |(slotCount (keptWord R (words x.1)) s:ℝ)-(Fintype.card (OldSlots R):ℝ)*p.w s| ≤ a) ∧
  (∀ s, |(orbitDemand rev (requestCensus rev x.2) s:ℝ)-((2*n:ℕ):ℝ)*p.w s| ≤ a)

omit [Fintype W] in
/-- Pointwise stock on the exact retained shorter census. The guard
depends only on old physical letters and old—not full—requests, so
conditioning on it cannot reweight a fresh independent star word. -/
theorem old_band_common_room {a p₀ : ℝ} (x : W × (Fin n → A)) (L k : ℕ)
    (hx : oldBandEvent (rev:=rev) R words p a x)
    (hsize : 2*n ≤ Fintype.card (OldSlots R))
    (h₀ : ∀ s, p₀ ≤ p.w s)
    (slack : (L+k:ℕ)+2*a ≤ ((Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ))*p₀) :
    ∀ s, L+k ≤ preCutStock (keptWord R (words x.1)) (requestCensus rev x.2) s := by
  intro s
  have hm : 0 ≤ (Fintype.card (OldSlots R):ℝ)-((2*n:ℕ):ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hsize)
  have lo := (abs_le.mp (hx.1 s)).1
  have hi := (abs_le.mp (hx.2 s)).2
  have hs := mul_le_mul_of_nonneg_left (h₀ s) hm
  have diff : ((L+k:ℕ):ℝ) + (orbitDemand rev (requestCensus rev x.2) s:ℝ) ≤
      (slotCount (keptWord R (words x.1)) s:ℝ) := by
    nlinarith only [lo,hi,hs,slack]
  unfold preCutStock
  have hdiff : (L+k) + orbitDemand rev (requestCensus rev x.2) s ≤
      slotCount (keptWord R (words x.1)) s := by exact_mod_cast diff
  omega

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.inherited_old_stockband
#print axioms Response.ERLower.ReportFixed.old_band_common_room

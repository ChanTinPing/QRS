module

public import ERReportStageRateStock
@[expose] public section

/-! D2 scalar tariff measured in the parameters of the actual buffered
macro stage. No source stock norm or root-rate hypothesis is external. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A O : Type} [Fintype A] [Fintype O]
    {d : ℝ} {l k j n t H : ℕ} {hd : 0 < d} {stars : Stars l A k}
    {rev : A → A} {a : ℝ}
    (b : Buffer hd stars rev j (n+t) H a)

def reportSlotTol (l j : ℕ) (a : ℝ) : ℝ := a/(2*(j*B l:ℕ))

def reportRemainderTol (H : ℕ) (a : ℝ) : ℝ := a/(H:ℝ)

def reportBufferEps (l j H t : ℕ) (a p₀ L : ℝ) : ℝ :=
  let δ := (reportRemainderTol H a + reportSlotTol l j a)/(p₀-reportSlotTol l j a)
  let τ := (t:ℝ)*(((2*H+t:ℕ):ℝ)/L)
  δ+(1+δ)*τ

omit [Fintype A] in
theorem physicalSlots_card : Fintype.card (Response.ER.Profile.Slots (j*B l)) = 2*(j*B l) := by
  simp [Response.ER.Profile.Slots,Nat.mul_comm]

theorem buffer_slot_norm
    (z : b.trial.Prefix) (s : A) :
    |(slotCount (b.trial.words z.val.1) s:ℝ)/(Fintype.card (Response.ER.Profile.Slots (j*B l)):ℝ) -
      (Macro.marginal hd stars).w s| ≤ reportSlotTol l j a := by
  have h := z.property.1 s
  change |((Pairing.blank rev (b.trial.words z.val.1)).stock s:ℝ) -
    ((2*(j*B l):ℕ):ℝ)*(Macro.marginal hd stars).w s| ≤ a at h
  rw [all_slots_blank] at h
  have p : 0 < ((2*(j*B l):ℕ):ℝ) := by
    exact_mod_cast (mul_pos (by decide : 0 < 2) (mul_pos b.blocks (B_pos l)))
  rw [physicalSlots_card,div_sub' p.ne',abs_div,abs_of_pos p]
  exact (div_le_div_of_nonneg_right h p.le).trans_eq (by
    unfold reportSlotTol
    push_cast
    rfl)

theorem buffer_stock_norm (hH : 0 < H) (z : b.trial.Prefix) (s : A) :
    |((sewBlank b.trial.hr (b.trial.canonicalPrefix z)).stock s:ℝ)/((2*H:ℕ):ℝ) -
      (Macro.marginal hd stars).w s| ≤ reportRemainderTol H a := by
  let _ : NeZero (2*H) := ⟨by omega⟩
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have scale : 2*a ≤ 2*(H:ℝ)*reportRemainderTol H a := by
    unfold reportRemainderTol
    field_simp
    rfl
  exact b.near scale ⟨z,b.trial.canonicalPrefix z⟩ s

set_option maxHeartbeats 700000 in
theorem buffer_splice_parameters
    (R : Finset (Response.ER.Profile.Slots (j*B l))) (r : Response.ER.Profile.Slots (j*B l))
    (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    {p₀ L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (hp₀ : ∀ a, p₀ ≤ (Macro.marginal hd stars).w a)
    (hslot : L+1+a ≤ ((2*(j*B l):ℕ):ℝ)*p₀)
    (hdemand : 2*(t:ℝ)+a ≤ ((2*(n+t):ℕ):ℝ)*p₀)
    (hη : reportSlotTol l j a < p₀)
    :
    1 ≤ 2*B l ∧
    (∀ (z : b.trial.Prefix) s, 2*t ≤ orbitDemand rev (requestCensus rev z.val.2) s) ∧
    0 < ((2*H:ℕ):ℝ)/(Fintype.card (Response.ER.Profile.Slots (j*B l)):ℝ) ∧
    0 ≤ reportBufferEps l j H t a p₀ L ∧
    (∀ z : b.trial.Prefix,
      |stageRootRate b.trial R r z-(((2*H:ℕ):ℝ)/(Fintype.card (Response.ER.Profile.Slots (j*B l)):ℝ))| ≤
        (((2*H:ℕ):ℝ)/(Fintype.card (Response.ER.Profile.Slots (j*B l)):ℝ))*reportBufferEps l j H t a p₀ L) := by
  have demand (z : b.trial.Prefix) (s : A) :
      2*t ≤ orbitDemand rev (requestCensus rev z.val.2) s := by
    have e := (abs_le.mp (z.property.2 s)).1
    have hp := mul_le_mul_of_nonneg_left (hp₀ s)
      (Nat.cast_nonneg (α := ℝ) (2*(n+t)))
    have E : (2*(t:ℝ)) ≤ (orbitDemand rev (requestCensus rev z.val.2) s:ℝ) := by
      change (-a) ≤ ((Pairing.demand rev (Pairing.asks rev z.val.2) s:ℕ):ℝ) -
        ((2*(n+t):ℕ):ℝ)*(Macro.marginal hd stars).w s at e
      rw [← orbitDemand_actual_list rev b.invol z.val.2] at e
      change (2*(t:ℝ)) ≤ (orbitDemand rev (vector (List.ofFn (orbitOf rev ∘ z.val.2))) s:ℝ)
      linarith only [e,hp,hdemand]
    exact_mod_cast E
  have supply (z : b.trial.Prefix) (s : A) :
      L+1 ≤ (slotCount (b.trial.words z.val.1) s:ℝ) := by
    have e := (abs_le.mp (z.property.1 s)).1
    change (-a) ≤ ((Pairing.blank rev (b.trial.words z.val.1)).stock s:ℝ) -
      ((2*(j*B l):ℕ):ℝ)*(Macro.marginal hd stars).w s at e
    rw [all_slots_blank] at e
    have hp := mul_le_mul_of_nonneg_left (hp₀ s)
      (Nat.cast_nonneg (α := ℝ) (2*(j*B l)))
    linarith only [e,hp,hslot]
  have hb : 1 ≤ 2*B l := by have := B_pos l; omega
  let num := ((2*H:ℕ):ℝ)
  let den := (Fintype.card (Response.ER.Profile.Slots (j*B l)):ℝ)
  have hc : 0 < num/den := by
    unfold num den
    rw [physicalSlots_card]
    exact div_pos (by exact_mod_cast (by omega : 0 < 2*H))
      (by exact_mod_cast (by have := B_pos l; have := b.blocks; positivity : 0 < 2*(j*B l)))
  have hε : 0 ≤ reportBufferEps l j H t a p₀ L := by
    have hR : 0 ≤ a := b.radius
    have hs : 0 ≤ reportSlotTol l j a := by
      unfold reportSlotTol
      exact div_nonneg hR (by positivity)
    have hr' : 0 ≤ reportRemainderTol H a := by
      unfold reportRemainderTol
      exact div_nonneg hR (Nat.cast_nonneg _)
    have hd' : 0 ≤ p₀ - reportSlotTol l j a := sub_nonneg.mpr hη.le
    have hδ : 0 ≤ (reportRemainderTol H a + reportSlotTol l j a) /
        (p₀ - reportSlotTol l j a) := div_nonneg (add_nonneg hr' hs) hd'
    have hτ : 0 ≤ (t:ℝ) * (((2*H+t:ℕ):ℝ)/L) := by positivity
    exact add_nonneg hδ (mul_nonneg (add_nonneg zero_le_one hδ) hτ)
  have hrel (z : b.trial.Prefix) :
      |stageRootRate b.trial R r z-num/den| ≤ (num/den)*reportBufferEps l j H t a p₀ L :=
    actual_stage_rate_of_stock b.trial R r hr e hb z (demand z)
      (Macro.marginal hd stars).w (show 0 < 2*H by omega) hL hp₀ hη
      (buffer_stock_norm b hH z) (buffer_slot_norm b z) (supply z)
  exact ⟨hb,demand,hc,hε,hrel⟩

set_option maxHeartbeats 700000 in
/-- Only stage scales and the genuine iid report alphabet floor are
inputs. In particular, the conditional root rate is derived from the
actual original tape and ordered demands, not a second latent prior. -/
theorem buffer_stage_orbit_splice
    (R : Finset (Response.ER.Profile.Slots (j*B l))) (r : Response.ER.Profile.Slots (j*B l))
    (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    (emit : (z : Input l A k j) → Pairing rev (b.trial.words z) → Probe.Law O)
    (fallback : Input l A k j → Counts (RequestOrbit rev) → Probe.Law O)
    {p₀ L : ℝ} (hH : 0 < H) (hp : 0 < p₀) (hL : 0 < L)
    (hp₀ : ∀ a, p₀ ≤ (Macro.marginal hd stars).w a)
    (hslot : L+1+a ≤ ((2*(j*B l):ℕ):ℝ)*p₀)
    (hdemand : 2*(t:ℝ)+a ≤ ((2*(n+t):ℕ):ℝ)*p₀)
    (hη : reportSlotTol l j a < p₀)
    (hsmall : reportBufferEps l j H t a p₀ L ≤ 1/2) :
    posteriorL1 (SATGraph.mix (after b.trial.original (keep (stageRootEvent b.trial R r)))
        (fun x => emit (b.trial.raw x) (b.trial.state x)))
      (reattachedStage b.trial R r hr emit fallback) ≤
      4*reportBufferEps l j H t a p₀ L + 2*exposure A l j (n+t) a + (t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀) := by
  obtain ⟨hb, demand, hc, hε, hrel⟩ :=
    buffer_splice_parameters b R r hr e hH hL hp₀ hslot hdemand hη
  apply (actual_stage_orbit_splice b.trial R r hr e emit fallback hb demand hc hε hsmall hrel hp hp₀).trans
  have rare := bands_bad hd stars rev b.invol b.sym b.blocks b.requests b.radius
  change bad (prefixLaw b.trial.q b.trial.requests (n+t)) b.trial.event ≤ _ at rare
  linarith only [rare]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.buffer_stage_orbit_splice

module

public import BookJointSurvivalTranscriptMeasurable
@[expose] public section

/-! The physical zero-extra event projects off all dummy coordinates
exactly and therefore keeps the full product of initial root costs. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookPrivateCavity PhysicalInvocation FirstRead
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

section Zero
variable {g : Graph} {os : List Offer} {B : ℕ} {F : Finset Edge}

noncomputable def seedClockZero (hinit : ∀ T ∈ os, Eligible g T)
    (hF : F ⊆ g.toFinset) (D : ℕ) : Set (OfferType os → ℝ) :=
  {x | let tr := seedTrace (B := B) hF (physicalTapeExtend os x) D
       tr.2 = true ∧ seedExtra hinit hF tr.1 = ∅}

theorem seedClockZero_measurable (hinit : ∀ T ∈ os, Eligible g T)
    (hF : F ⊆ g.toFinset) (D : ℕ) :
    MeasurableSet (seedClockZero (B := B) hinit hF D) := by
  let get := fun (x : OfferType os → ℝ) (o : Address (SeedTag F) g os B) => x o.2
  have h := timedBook_fibers get (fun o => measurable_pi_apply o.2) catalog nextCall D
    (seedCalls os B hF) 1
  unfold seedClockZero seedTrace
  simpa only [physicalTapeExtend_apply] using
    h.event (fun tr => tr.2 = true ∧ seedExtra hinit hF tr.1 = ∅)

def SeedPrivateUpper (hF : F ⊆ g.toFinset) (os : List Offer) (B D : ℕ) (d eta : ℝ) : Prop :=
  ∀ tag : SeedTag F,
    (callMass (rootCall (os := os) (L := B) tag {seedEmbed hF tag}) D 1).toReal ≤
      (1+eta)*benchmark d 1

theorem actual_seed_zero_upper (hinit : ∀ T ∈ os, Eligible g T)
    (hF : F ⊆ g.toFinset) (D : ℕ) (hDepth : D ≤ B+1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hEnabled : ∀ T ∈ os, enabled F T = true)
    {d eta : ℝ}
    (hLocal : SeedPrivateUpper hF os B D d eta) :
    (offerClock os (seedClockZero (B := B) hinit hF D)).toReal ≤
      ((1+eta)*benchmark d 1)^F.card := by
  classical
  let O := Address (SeedTag F) g os B
  let K := OfferType os
  let p : K ↪ (O ⊕ K) := ⟨Sum.inr,Sum.inr_injective⟩
  let A := seedClockZero (B := B) hinit hF D
  have hPre : ((fun (z : Tape O K ℝ) i => z (p i)) ⁻¹' A) =
    canonicalZeroEvent (L := B) hinit (seedTags F) (fun tag => {seedEmbed hF tag})
      D 1 F (extraSupport F) := by
    ext z
    have hz := congrArg Prod.snd (timedBook_reads (fun (o : O) => z (.inr o.2))
      catalog nextCall D 1 (seedCalls os B hF))
    simp only [seedCalls,List.map_map,Function.comp_def] at hz
    simp only [Set.mem_preimage,A,seedClockZero,seedTrace,physicalTapeExtend_apply,
      canonicalZeroEvent,rootInput,seedCalls,seedExtra,p]
    let Y := (timedBook (fun (o : O) => z (.inr o.2)) catalog nextCall D 1 (seedCalls os B hF))
    let W := ((Eager.book (fun (o : O) => catalog (nextCall o)) D
      (rootInput (L := B) (os := os) (seedTags F) (fun tag => {seedEmbed hF tag}) (1:ℝ))).run
        (fun o => z (.inr o.2)))
    change Y.2 = true ∧ seedExtra hinit hF Y.1 = ∅ ↔ W.2 = true ∧ seedExtra hinit hF Y.1 = ∅
    change Y.2 = W.2 at hz
    rw [hz]
  have hp := (clock_marginal_embedding clockMeasure p).measure_preimage
    (seedClockZero_measurable (B := B) hinit hF D).nullMeasurableSet
  change _ = offerClock os A at hp
  rw [hPre] at hp
  have hP := actual_zero_extra_mass_le_product clockMeasure hinit (seedTags F)
    (fun tag => {seedEmbed hF tag}) D 1 F (extraSupport F) hCanon (seed_within hF)
    hEnabled (Finset.nodup_toList _) hDepth
    (fun tag _ => seed_calls_cover hF (rootCall (os := os) (L := B) tag {seedEmbed hF tag})
      (List.mem_map.mpr ⟨tag,by simp [seedTags],rfl⟩))
    (by
      intro tag _ j _ hne
      rw [seed_single_focus,seed_single_focus]
      exact Finset.disjoint_singleton.mpr (fun h => hne (Subtype.ext h)))
  rw [hp] at hP
  have hFin : (∏ tag ∈ (seedTags F).toFinset,
      (Measure.pi (fun _ : O => clockMeasure))
        (rootPass (rootCall tag {seedEmbed hF tag}) D 1)) ≠ ⊤ :=
    ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _)
  have h := ENNReal.toReal_mono hFin hP
  rw [ENNReal.toReal_prod] at h
  calc
    _ ≤ _ := h
    _ ≤ ∏ _tag ∈ (seedTags F).toFinset, (1+eta)*benchmark d 1 :=
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun tag _ => hLocal tag)
    _ = _ := by simp [seedTags]

end Zero
end JSP960.BookJointSurvival.Timeline


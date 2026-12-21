module

public import BookJointSurvivalCompletedCover
@[expose] public section

/-! The decoded certificate event can be bounded using independent
selected-clock coordinates chosen once from a fixed realization. The
choice is an enumeration of physical types, not a conditional history. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open PhysicalInvocation MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def physicalTapeExtend (os : List Offer) (x : OfferType os → ℝ) (T : Offer) : ℝ :=
  if h : T ∈ os.toFinset then x ⟨T,h⟩ else 0

@[simp] theorem physicalTapeExtend_apply (os : List Offer) (x : OfferType os → ℝ) (a : OfferType os) :
    physicalTapeExtend os x a.val = x a := by
  have hp := a.property
  simp [physicalTapeExtend,hp]

theorem shapeRequest_cutoff_member (G : LabelledPlane PhysicalShapeNode) (seed M : Finset Edge)
    (p : (ℕ × Edge) × (ℕ × Edge))
    (hp : Sum.inr p ∈ G.shapeRequests seed M) : shapeBirthOffer p.2 ∈ G.shapeBan := by
  classical
  have hh : (p.1 ∈ G.visibleBirthList ∧ p.2 ∈ G.visibleBirthList) ∧ G.visiblePairCut M p.1 p.2 := by
    simpa [LabelledPlane.shapeRequests] using hp
  exact Finset.mem_image.mpr ⟨p.2,List.mem_toFinset.mpr hh.1.2,rfl⟩

noncomputable def clockSlotOfRequest {g : Graph} {os : List Offer} {N : ℕ}
    (lengths : Fin N → ℕ) (key : (Σ j, Fin (lengths j)) ↪ OfferType os)
    (G : LabelledPlane PhysicalShapeNode) (seed M : Finset Edge)
    (hMap : ∀ T, T ∈ G.shapeBan → ∃ a, (key a).val = T)
    (q : {q // q ∈ G.shapeRequests seed M}) : StaticAssaySlot lengths g where
  focus := requestHostFocus g q.val
  endOrCut := match q with
    | ⟨.inl _,_⟩ => none
    | ⟨.inr p,hp⟩ =>
      some (Classical.choose (hMap _ (shapeRequest_cutoff_member G seed M p hp)))

theorem clockSlotOfRequest_cut_eq {g : Graph} {os : List Offer} {N : ℕ}
    (lengths : Fin N → ℕ) (key : (Σ j, Fin (lengths j)) ↪ OfferType os)
    (G : LabelledPlane PhysicalShapeNode) (seed M : Finset Edge)
    (hMap : ∀ T, T ∈ G.shapeBan → ∃ a, (key a).val = T)
    (q : {q // q ∈ G.shapeRequests seed M}) (t : ℝ) (x : OfferType os → ℝ) :
    (clockSlotOfRequest (g := g) lengths key G seed M hMap q).cut t
      (packCore lengths (fun a => x (key a))) =
      shapeRequestTime (physicalTapeExtend os x) t q.val := by
  obtain ⟨a,ha⟩ := q
  cases a with
  | inl e => rfl
  | inr p =>
    let v := Classical.choose (hMap _ (shapeRequest_cutoff_member G seed M p ha))
    have hv : (key v).val = shapeBirthOffer p.2 :=
      Classical.choose_spec (hMap _ (shapeRequest_cutoff_member G seed M p ha))
    change x (key v) = physicalTapeExtend os x (shapeBirthOffer p.2)
    rw [← hv,physicalTapeExtend_apply]

set_option maxHeartbeats 1000000 in
theorem decoded_certificate_mass_with_fixed_numbering
    {N : ℕ} (lengths : Fin N → ℕ) {g : Graph} {os : List Offer}
    (key : (Σ j, Fin (lengths j)) ↪ OfferType os)
    (G : LabelledPlane PhysicalShapeNode) (seed M : Finset Edge)
    (hMap : ∀ T, T ∈ G.shapeBan → ∃ a, (key a).val = T)
    (hBan : ∀ T : OfferType os, T.val ∈ G.shapeBan ↔ T ∈ Set.range key)
    (B D : ℕ) (t : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (β : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hPos : (∫⁻ v,w v ∂μ) ≠ 0) (hFin : (∫⁻ v,w v ∂μ) < ⊤)
    (hStrict : ∀ x : OfferType os → ℝ, G.shapeClockOrder M (physicalTapeExtend os x) →
      ∀ j, StrictMono (fun i : Fin (lengths j) => x (key ⟨j,i⟩)))
    (hPriv : ∀ u : CoreTimeArray lengths, (∀ j, StrictMono (u j)) →
      (∏ q : {q // q ∈ G.shapeRequests seed M},
        PriorityClockLaw.clockMeasure μ {x : Address Unit g (trimOffers os G.shapeBan) B → ℝ |
          ((shapeReplayScanner G B D
            ((clockSlotOfRequest (g := g) lengths key G seed M hMap q).cut t u) q.val).run x).2 = true})
        ≤ β * ∏ j, ∏ i, w (u j i)) :
    PriorityClockLaw.clockMeasure μ
      {x : OfferType os → ℝ | decodedCertificateGood (g := g) (os := os) G seed M D B t
        (physicalTapeExtend os x)} ≤
      β * ∏ j, (∫⁻ v, w v ∂μ)^(lengths j) * ((lengths j).factorial : ℝ≥0∞)⁻¹ := by
  classical
  let slot := clockSlotOfRequest (g := g) lengths key G seed M hMap
  refine static_plan_mass_upper lengths G.shapeBan key hBan B D t slot μ _ ?_ β w hw hPos hFin ?_
  · intro x hx
    refine ⟨hStrict x hx.1,?_⟩
    have hOne (q : {q // q ∈ G.shapeRequests seed M}) :
        (Eager.scanner (catalog ∘ nextCall) D ((slot q).cut t (packCore lengths (fun a => x (key a))))
          (catalog ((slot q).replayRoot os G.shapeBan B))).run (fun a => x (thinType G.shapeBan a.2)) =
        (shapeReplayScanner G B D (shapeRequestTime (physicalTapeExtend os x) t q.val) q.val).run
          (fun o => physicalTapeExtend os x o.2.val) := by
      rw [clockSlotOfRequest_cut_eq lengths key G seed M hMap]
      congr 1
      funext o
      exact (physicalTapeExtend_apply os x (thinType G.shapeBan o.2)).symm
    have hChecks := hx.2
    unfold certifiedFiber at hChecks ⊢
    simpa only [hOne] using hChecks
  · exact hPriv

end JSP960.BookJointSurvival.Timeline

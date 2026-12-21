module

public import BookJointSurvivalPricedCap
@[expose] public section

/-! Uniform annealing interface for a finite decoder. The support is
selected by the decoder alone, never by the host or priority tape.
Pricing may be certified by one tape, but is a bound on an entire
deterministically decoded clock event. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.WitnessMass
open JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity Timeline MeasureTheory Set
open scoped BigOperators

abbrev PhysicalDecoded := LabelledPlane PhysicalShapeNode × Finset Edge × Finset Edge

noncomputable def offerClock (os : List Offer) : Measure (OfferType os → ℝ) :=
  PriorityClockLaw.clockMeasure clockMeasure

noncomputable def physicalDecodedEvent (g : Graph) (os : List Offer) (roots : Finset Edge)
    (fuel L : ℕ) (G : LabelledPlane PhysicalShapeNode) (M : Finset Edge) :
    Set (OfferType os → ℝ) :=
  {x | decodedCertificateGood (g := g) (os := os) G roots M fuel L 1
    (physicalTapeExtend os x)}

noncomputable def decoderPaidGate {H J : Type*} (host : H → Graph) (good : H → Bool)
    (decode : J → Option PhysicalDecoded) (size : J → ℕ) (c : J) (h : H) : Bool := by
  classical
  exact match decode c with
  | none => false
  | some (_,_,E) => good h && decide (E.card = size c ∧ E ⊆ (host h).toFinset)

noncomputable def decoderPaidEvent {H J : Type*} (host : H → Graph) (os : H → List Offer)
    (good : H → Bool) (decode : J → Option PhysicalDecoded) (size : J → ℕ) (price : J → ℝ)
    (roots : Finset Edge) (fuel L : ℕ) (c : J) (h : H) : Set (OfferType (os h) → ℝ) := by
  classical
  exact if decoderPaidGate host good decode size c h = true then
    match decode c with
    | none => ∅
    | some (G,M,_) =>
      let E := physicalDecodedEvent (host h) (os h) roots fuel L G M
      if (offerClock (os h) E).toReal ≤ price c then E else ∅
  else ∅

theorem decoderPaidEvent_mem {H J : Type*} (host : H → Graph) (os : H → List Offer)
    (good : H → Bool) (decode : J → Option PhysicalDecoded) (size : J → ℕ) (price : J → ℝ)
    (roots : Finset Edge) (fuel L : ℕ) (c : J) (h : H) (G : LabelledPlane PhysicalShapeNode)
    (M E : Finset Edge) (hDecode : decode c = some (G,M,E)) (hGood : good h = true)
    (hSize : E.card = size c) (hHost : E ⊆ (host h).toFinset)
    (hPay : (offerClock (os h) (physicalDecodedEvent (host h) (os h) roots fuel L G M)).toReal ≤
      price c) :
    physicalDecodedEvent (host h) (os h) roots fuel L G M ⊆
      decoderPaidEvent host os good decode size price roots fuel L c h := by
  classical
  simp [decoderPaidEvent,decoderPaidGate,hDecode,hGood,hSize,hHost,hPay]

theorem decoderPaidGate_spread {H J : Type*} (Q : OutcomeLaw H) (host : H → Graph)
    (good : H → Bool) (decode : J → Option PhysicalDecoded) (size : J → ℕ)
    {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hSpread : ∀ E : Finset Edge, ((∃ c G M, decode c = some (G,M,E) ∧ E.card = size c)) →
      prob Q (fun h => good h && decide (E ⊆ (host h).toFinset)) ≤ C*p^E.card) (c : J) :
    prob Q (decoderPaidGate host good decode size c) ≤ C*p^(size c) := by
  classical
  rcases hDec : decode c with _ | ⟨G,M,E⟩
  · simpa [decoderPaidGate,hDec,prob,bit] using (show 0 ≤ C*p^(size c) by positivity)
  · by_cases hs : E.card = size c
    · rw [show decoderPaidGate host good decode size c =
          (fun h => good h && decide (E ⊆ (host h).toFinset)) by
        funext h
        simp [decoderPaidGate,hDec,hs]]
      exact hs ▸ hSpread E ⟨c,G,M,hDec,hs⟩
    · simpa [decoderPaidGate,hDec,hs,prob,bit] using (show 0 ≤ C*p^(size c) by positivity)

theorem decoderPaidEvent_mass {H J : Type*} (host : H → Graph) (os : H → List Offer)
    (good : H → Bool) (decode : J → Option PhysicalDecoded) (size : J → ℕ) (price : J → ℝ)
    (roots : Finset Edge) (fuel L : ℕ) (hPrice : ∀ c, 0 ≤ price c) (c : J) (h : H) :
    (offerClock (os h) (decoderPaidEvent host os good decode size price roots fuel L c h)).toReal ≤
      price c := by
  unfold decoderPaidEvent
  split
  · split
    · simpa using hPrice c
    · dsimp only
      split
      · assumption
      · simpa using hPrice c
  · simpa using hPrice c

theorem decoderPaidEvent_gate {H J : Type*} (host : H → Graph) (os : H → List Offer)
    (good : H → Bool) (decode : J → Option PhysicalDecoded) (size : J → ℕ) (price : J → ℝ)
    (roots : Finset Edge) (fuel L : ℕ) (c : J) (h : H) :
    ∀ x ∈ decoderPaidEvent host os good decode size price roots fuel L c h,
      decoderPaidGate host good decode size c h = true := by
  intro x hx
  by_contra hh
  simp [decoderPaidEvent,hh] at hx

theorem mixed_physical_decoder_bound {H J : Type*} [Fintype J] (Q : OutcomeLaw H)
    (host : H → Graph) (os : H → List Offer) (good : H → Bool)
    (decode : J → Option PhysicalDecoded) (size : J → ℕ) (price : J → ℝ)
    (roots : Finset Edge) (fuel L : ℕ) (A : ∀ h, Set (OfferType (os h) → ℝ))
    {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hPrice : ∀ c, 0 ≤ price c)
    (hSpread : ∀ E : Finset Edge, ((∃ c G M, decode c = some (G,M,E) ∧ E.card = size c)) →
      prob Q (fun h => good h && decide (E ⊆ (host h).toFinset)) ≤ C*p^E.card)
    (hCover : ∀ h ∈ Q.outcomes, ∀ x ∈ A h, good h = true ∧
      ∃ c G M E, decode c = some (G,M,E) ∧ E.card = size c ∧ E ⊆ (host h).toFinset ∧
      x ∈ physicalDecodedEvent (host h) (os h) roots fuel L G M ∧
      (offerClock (os h) (physicalDecodedEvent (host h) (os h) roots fuel L G M)).toReal ≤ price c) :
    mixedClockMass Q (fun h => offerClock (os h)) A ≤ ∑ c, (C*p^size c)*price c := by
  classical
  have h := mixed_clock_cover Q (fun h => offerClock (os h)) (fun h => by
      unfold offerClock PriorityClockLaw.clockMeasure
      infer_instance)
    A (decoderPaidEvent host os good decode size price roots fuel L)
    (decoderPaidGate host good decode size) price
    (by
      intro h hh x hx
      obtain ⟨hg,c,G,M,E,hD,hK,hE,hx,hP⟩ := hCover h hh x hx
      exact ⟨c,decoderPaidEvent_mem host os good decode size price roots fuel L
        c h G M E hD hg hK hE hP hx⟩)
    (decoderPaidEvent_gate host os good decode size price roots fuel L)
    (fun c h _ _ => decoderPaidEvent_mass host os good decode size price roots fuel L hPrice c h)
  exact h.trans (Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_right (decoderPaidGate_spread Q host good decode size hC hp hSpread c) (hPrice c))

end JSP960.BookJointSurvival


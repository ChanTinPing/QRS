module

public import TrueFourCycleActualPricedPacket
public import TrueFourCycleStampedSeries
@[expose] public section

/-! Feed the fixed decoded prices into the absolute marked expectation.
All decoded supports are fixed before the prefix is sampled. The true
packet theorem supplies the witness premise for an actual geometry
class; here no arbitrary union over pivots is paid again. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

structure DecodedMixedStamp (b : ℕ) where
  shape : LabelledPlane PhysicalShapeNode
  extras : Finset Edge
  marks : Finset Edge
  pivot : Offer
  count : shape.shapeBan.card = b

def decodeMixedStamp {n b j c J : ℕ} (seed : Finset Edge) (seen : Finset ℕ)
    (stamp : StampedMixedShape n seed.card b j c J) : Option (DecodedMixedStamp b) := do
  let (G,E,M) ← decodeNumericShape seed seen stamp.1
  let T ← decodePivotInScaffold (G.decodedScaffold seed E) stamp.2.1.1 stamp.2.1.2
  if hg : G.shapeBan.card = b then some ⟨G,E,M,T,hg⟩ else none

theorem decodeMixedStamp_of {n b j c J : ℕ} (seed : Finset Edge) (seen : Finset ℕ)
    (stamp : StampedMixedShape n seed.card b j c J) (D : DecodedMixedStamp b)
    (hSc : decodeNumericShape seed seen stamp.1 = some (D.shape,D.extras,D.marks))
    (hPi : decodePivotInScaffold (D.shape.decodedScaffold seed D.extras) stamp.2.1.1 stamp.2.1.2 =
      some D.pivot) :
    decodeMixedStamp seed seen stamp = some D := by
  unfold decodeMixedStamp
  rw [hSc]
  change (decodePivotInScaffold (D.shape.decodedScaffold seed D.extras) stamp.2.1.1 stamp.2.1.2).bind
    (fun T => if h : D.shape.shapeBan.card = b then
      some (⟨D.shape,D.extras,D.marks,T,h⟩ : DecodedMixedStamp b) else none) = some D
  rw [hPi]
  change (if h : D.shape.shapeBan.card = b then
    some (⟨D.shape,D.extras,D.marks,D.pivot,h⟩ : DecodedMixedStamp b) else none) = some D
  rw [dite_eq_left D.count]

def stampedMixedEvent {n b j c J W : ℕ} {g : Graph} {os : List Offer}
    (seed : Finset Edge) (seen : Finset ℕ) (B D : ℕ)
    (fallback : Fin J) (replica : Offer → Fin J → Offer → Fin W)
    (stamp : StampedMixedShape n seed.card b j c J) : Set (OfferType os × Fin W → ℝ) :=
  match decodeMixedStamp seed seen stamp with
  | none => ∅
  | some S => {x | mixedPairCertificate (g := g) S.shape seed S.marks B D
      (decodeMixedJobWord S.shape S.count fallback stamp.2.2) (replica S.pivot) x}

set_option maxHeartbeats 1900000 in
theorem decoded_absolute_marked_clock_series
    {H I : Type*} [Fintype I]
    (prefixes : OutcomeLaw H) (host : H → Graph) (os : H → List Offer)
    (target : I ↪ Offer) (guard : H → Bool)
    (seed : Finset Edge) (seen : Finset ℕ) (B D n j c J W M : ℕ)
    (fallback : Fin J) (replica : H → Offer → Fin J → Offer → Fin W)
    (A : I → (h : H) → Set (OfferType (os h) × Fin W → ℝ))
    {p α π β : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α) (hπ : 0 ≤ π) (hβ : 0 ≤ β)
    (hSpread : ∀ C : Finset Edge, C.card ≤ seed.card+j+2*M →
      prob prefixes (fun h => guard h &&
      decide (C ⊆ (host h).toFinset)) ≤ π*p^C.card)
    (hWitness : ∀ i h, h ∈ prefixes.outcomes → ∀ x ∈ A i h, guard h = true ∧
      ∃ (b : Fin M) (code : StampedMixedShape n seed.card b.val j c J)
        (S : DecodedMixedStamp b.val),
        decodeMixedStamp seed seen code = some S ∧ S.pivot = target i ∧
        (S.shape.decodedScaffold seed S.extras).card = seed.card+j+2*b.val ∧
        S.shape.decodedScaffold seed S.extras ⊆ (host h).toFinset ∧
        x ∈ stampedMixedEvent (g := host h) seed seen B D fallback (replica h) code ∧
        (PriorityClockLaw.clockMeasure clockMeasure
          (stampedMixedEvent (g := host h) (os := os h) seed seen B D fallback (replica h) code)).toReal ≤
          β*α^b.val/(b.val.factorial : ℝ)) :
    let E := (2*c+2)*j+2
    let R : ℝ := (seed.card+j+1 : ℕ)
    let N : ℝ := (27^3*n*J : ℕ)
    (∑ i, mixedClockMass prefixes (fun h =>
        (PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType (os h) × Fin W → ℝ))) (A i)) ≤
      (π*β*p^(seed.card+j)*((27^c)^j*2^E : ℕ)) *
      (R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  classical
  let X (h : H) := OfferType (os h) × Fin W → ℝ
  let clock (h : H) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
  let C := Σ b : Fin M, StampedMixedShape n seed.card b.val j c J
  let dec (q : C) := decodeMixedStamp seed seen q.2
  let mark0 (q : C) : Option I :=
    match (dec q : Option (DecodedMixedStamp q.1.val)) with
    | none => none
    | some S => if hi : ∃ i, target i = S.pivot then some (Classical.choose hi) else none
  let gate (q : C) (h : H) : Bool :=
    match dec q with
    | none => false
    | some S =>
      if (S.shape.decodedScaffold seed S.extras).card = seed.card+j+2*q.1.val
      then guard h && decide (S.shape.decodedScaffold seed S.extras ⊆ (host h).toFinset)
      else false
  let event (q : C) (h : H) : Set (X h) :=
    stampedMixedEvent (g := host h) seed seen B D fallback (replica h) q.2
  let cost (q : C) := β*α^q.1.val/(q.1.val.factorial:ℝ)
  let packet (q : C) (h : H) : Set (X h) :=
    if gate q h = true ∧ (clock h (event q h)).toReal ≤ cost q then event q h else ∅
  have hCover (i : I) (h : H) (hh : h ∈ prefixes.outcomes) (x : X h) (hx : x ∈ A i h) :
      ∃ q : C, mark0 q = some i ∧ x ∈ packet q h := by
    obtain ⟨hg,b,code,S,hd,hi,hCard,hSub,hxE,hb⟩ := hWitness i h hh x hx
    let q : C := ⟨b,code⟩
    have hD : dec q = some S := hd
    have hm : mark0 q = some i := by
      unfold mark0
      rw [hD]
      change (if hi : ∃ i, target i = S.pivot then some (Classical.choose hi) else none) = some i
      have he : ∃ i, target i = S.pivot := ⟨i,hi.symm⟩
      rw [dite_eq_left he]
      rw [target.injective ((Classical.choose_spec he).trans hi)]
    have hG : gate q h = true := by
      unfold gate
      rw [hD]
      simp only [q,hCard,ite_eq_left,hg,hSub,decide_true,Bool.and_self]
    have he : gate q h = true ∧ (clock h (event q h)).toReal ≤ cost q := ⟨hG,hb⟩
    refine ⟨q,hm,?_⟩
    rw [show packet q h = event q h from ite_eq_left he]
    exact hxE
  have hSup (q : C) (h : H) (x : X h) (hx : x ∈ packet q h) : gate q h = true := by
    by_cases hh : gate q h = true ∧ (clock h (event q h)).toReal ≤ cost q
    · exact hh.1
    · simp [packet,hh] at hx
  have hBound (q : C) (h : H) (_ : h ∈ prefixes.outcomes) (_ : gate q h = true) :
      (clock h (packet q h)).toReal ≤ cost q := by
    by_cases hh : gate q h = true ∧ (clock h (event q h)).toReal ≤ cost q
    · rw [show packet q h = event q h from ite_eq_left hh]
      exact hh.2
    · rw [show packet q h = ∅ from ite_eq_right hh,measure_empty,ENNReal.toReal_zero]
      dsimp [cost]
      positivity
  have hS (q : C) : prob prefixes (gate q) ≤ π*p^(seed.card+j+2*q.1.val) := by
    cases hd : dec q with
    | none =>
      have hg : gate q = fun _ => false := by funext h; simp [gate,hd]
      rw [hg]
      have hz : prob prefixes (fun _ => false) = 0 := by simp [prob,bit]
      rw [hz]
      positivity
    | some S =>
      by_cases hh : (S.shape.decodedScaffold seed S.extras).card = seed.card+j+2*q.1.val
      · have hg : gate q = fun h => guard h &&
            decide (S.shape.decodedScaffold seed S.extras ⊆ (host h).toFinset) := by
          funext h
          simp [gate,hd,hh]
        rw [hg,← hh]
        apply hSpread
        rw [hh]
        have hb := q.1.isLt
        omega
      · have hg : gate q = fun _ => false := by funext h; simp [gate,hd,hh]
        rw [hg]
        have hz : prob prefixes (fun _ => false) = 0 := by simp [prob,bit]
        rw [hz]
        positivity
  have hFin (h : H) : IsFiniteMeasure (clock h) := by
    dsimp [clock,PriorityClockLaw.clockMeasure]
    infer_instance
  exact stamped_mixed_clock_series prefixes clock hFin n seed.card j c J M
    A packet (fun q _ => mark0 q) gate hp hα hπ hβ hCover hSup hS hBound

end
end JSP960.TrueFourCycle


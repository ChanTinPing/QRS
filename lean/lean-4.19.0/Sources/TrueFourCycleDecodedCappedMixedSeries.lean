module

public import TrueFourCycleCappedMixedSeries
public import TrueFourCycleMixedClosedMass
public import TrueFourCycleStampedWord
@[expose] public section

/-! Decode each first-crossing packet *before* sampling the prefix.
Its good-prefix gate asserts the exact padded spread support,
including the two unpaid newborn spokes. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

structure DecodedCappedMixed (b : ℕ) where
  shape : LabelledPlane PhysicalShapeNode
  marks : Finset Edge
  support : Finset Edge
  count : shape.shapeBan.card = b

def decodeCappedMixed {n b j k C J : ℕ} (seed : Finset Edge) (seen : Finset ℕ)
    (code : CappedMixedShape n seed.card b j k C J) : Option (DecodedCappedMixed b) := do
  let (G,M,X) ← decodeCappedShape seed seen code.1
  if h : G.shapeBan.card = b then some ⟨G,M,X,h⟩ else none

def cappedMixedEvent {n b j k C J W : ℕ} {g : Graph} {os : List Offer}
    (seed : Finset Edge) (seen : Finset ℕ) (B D : ℕ) (fallback : Fin J)
    (replica : Fin J → Offer → Fin W)
    (code : CappedMixedShape n seed.card b j k C J) : Set (OfferType os × Fin W → ℝ) :=
  match decodeCappedMixed seed seen code with
  | none => ∅
  | some S => {x | mixedPairCertificate (g := g) S.shape seed S.marks B D
      (decodeMixedJobWord S.shape S.count fallback code.2) replica x}

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem decoded_capped_mixed_clock_series
    {H : Type*} (prefixes : OutcomeLaw H) (host : H → Graph) (os : H → List Offer)
    (guard : H → Bool) (seed : Finset Edge) (seen : Finset ℕ) (B D n q C J W M : ℕ)
    (fallback : Fin J) (replica : H → Fin J → Offer → Fin W)
    (A : (h : H) → Set (OfferType (os h) × Fin W → ℝ))
    {p α π β : ℝ} (hp : 0 ≤ p) (hα : 0 ≤ α) (hπ : 0 ≤ π) (hβ : 0 ≤ β)
    (hSpread : ∀ X : Finset Edge, X.card ≤ seed.card+q+2*M →
      prob prefixes (fun h => guard h && decide (X ⊆ (host h).toFinset)) ≤ π*p^X.card)
    (hWitness : ∀ h, h ∈ prefixes.outcomes → ∀ x ∈ A h, guard h = true ∧
      ∃ (b : Fin M) (j : Fin (q+1))
        (code : CappedMixedShape n seed.card b.val j.val (q-j.val) C J)
        (S : DecodedCappedMixed b.val),
        decodeCappedMixed seed seen code = some S ∧
        S.support.card = seed.card+q+2*(b.val+1) ∧ S.support ⊆ (host h).toFinset ∧
        x ∈ cappedMixedEvent (g := host h) seed seen B D fallback (replica h) code ∧
        (PriorityClockLaw.clockMeasure clockMeasure
          (cappedMixedEvent (g := host h) (os := os h) seed seen B D fallback (replica h) code)).toReal ≤
          β*α^b.val/(b.val.factorial : ℝ)) :
    let r := seed.card
    let E := 2*q+C+1
    let R : ℝ := (r+q+1 : ℕ)
    let N : ℝ := (27^3*n*J : ℕ)
    let A₀ : ℝ := ((q+1)*n*27^C*(r+q+1)^C*2^E : ℕ)
    mixedClockMass prefixes (fun h =>
        (PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType (os h) × Fin W → ℝ))) A ≤
      (π*β*p^(r+q+2)*A₀)*(R^E*(E.factorial : ℝ)*Real.exp 1*Real.exp (Real.exp 1*(N*p^2*α))) := by
  classical
  let X (h : H) := OfferType (os h) × Fin W → ℝ
  let law (h : H) : Measure (X h) := PriorityClockLaw.clockMeasure clockMeasure
  let Q := CappedMixedPacketIndex n seed.card q C J M
  let dec (k : Q) := decodeCappedMixed seed seen k.2.2
  let event (k : Q) (h : H) : Set (X h) :=
    cappedMixedEvent (g := host h) seed seen B D fallback (replica h) k.2.2
  let gate (k : Q) (h : H) : Bool :=
    match dec k with
    | none => false
    | some S => if S.support.card = seed.card+q+2*(k.1.val+1) then
        guard h && decide (S.support ⊆ (host h).toFinset) else false
  let cost (k : Q) := β*α^k.1.val/(k.1.val.factorial : ℝ)
  let packet (k : Q) (h : H) : Set (X h) :=
    if gate k h = true ∧ (law h (event k h)).toReal ≤ cost k then event k h else ∅
  have hCover (h : H) (hh : h ∈ prefixes.outcomes) (x : X h) (hx : x ∈ A h) :
      ∃ k : Q, x ∈ packet k h := by
    obtain ⟨hg,b,j,code,S,hDec,hCard,hSub,he,hCost⟩ := hWitness h hh x hx
    let k : Q := ⟨b,j,code⟩
    have hG : gate k h = true := by
      unfold gate
      rw [show dec k = some S from hDec]
      simp only [k,hCard,ite_eq_left,hg,hSub,decide_true,Bool.and_self]
    refine ⟨k,?_⟩
    rw [show packet k h = event k h from ite_eq_left ⟨hG,hCost⟩]
    exact he
  have hSup (k : Q) (h : H) (x : X h) (hx : x ∈ packet k h) : gate k h = true := by
    by_cases hc : gate k h = true ∧ (law h (event k h)).toReal ≤ cost k
    · exact hc.1
    · simp [packet,hc] at hx
  have hBound (k : Q) (h : H) (_ : h ∈ prefixes.outcomes) (_ : gate k h = true) :
      (law h (packet k h)).toReal ≤ cost k := by
    by_cases hc : gate k h = true ∧ (law h (event k h)).toReal ≤ cost k
    · rw [show packet k h = event k h from ite_eq_left hc]
      exact hc.2
    · rw [show packet k h = ∅ from ite_eq_right hc,measure_empty,ENNReal.toReal_zero]
      dsimp [cost]
      positivity
  have hS (k : Q) : prob prefixes (gate k) ≤ π*p^(seed.card+q+2*(k.1.val+1)) := by
    cases hd : dec k with
    | none =>
      have hg : gate k = fun _ => false := by funext h; simp [gate,hd]
      rw [hg,show prob prefixes (fun _ => false) = 0 by simp [prob,bit]]
      positivity
    | some S =>
      by_cases hh : S.support.card = seed.card+q+2*(k.1.val+1)
      · have hg : gate k = fun h => guard h && decide (S.support ⊆ (host h).toFinset) := by
          funext h
          simp [gate,hd,hh]
        rw [hg,← hh]
        apply hSpread
        rw [hh]
        have hb := k.1.isLt
        omega
      · have hg : gate k = fun _ => false := by funext h; simp [gate,hd,hh]
        rw [hg,show prob prefixes (fun _ => false) = 0 by simp [prob,bit]]
        positivity
  have hFinite (h : H) : IsFiniteMeasure (law h) := by
    dsimp [law,PriorityClockLaw.clockMeasure]
    infer_instance
  exact capped_mixed_clock_series prefixes law hFinite n seed.card q C J M A packet gate
    hp hα hπ hβ hCover hSup hS hBound

end
end JSP960.TrueFourCycle

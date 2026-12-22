module

public import TrueFourCyclePreplantedDiagnosticSpread
public import BookJointSurvivalMixedAnneal
public import Mathlib.MeasureTheory.Measure.Real
@[expose] public section

/-! Suffix enumeration after a physical diagnostic stops. The
preplanted core steps have known labels even when they were not read
before the diagnostic; only a retained abstract off-core step uses
a fresh cavity row. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section
variable {A : Type*} [DecidableEq A]

def lateCandidateSet (row : List A → Finset A) (history : List A) : Option A → Finset A
  | none => row history
  | some x => {x}

def suffixWords (row : List A → Finset A) : List A → List (Option A) → Finset (List A)
  | _, [] => {[]}
  | pre, slot::slots =>
    (lateCandidateSet row pre slot).biUnion (fun x =>
      (suffixWords row (x::pre) slots).map ⟨List.cons x,fun _ _ h => (List.cons.inj h).2⟩)

def abstractSlotCount (slots : List (Option A)) : ℕ :=
  (slots.filter Option.isNone).length

def respectsSuffix (row : List A → Finset A) : List A → List (Option A) → List A → Prop
  | _, [], w => w = []
  | _, _::_, [] => False
  | pre, slot::slots, x::word =>
    x ∈ lateCandidateSet row pre slot ∧ respectsSuffix row (x::pre) slots word

theorem mem_suffixWords_iff (row : List A → Finset A)
    (pre : List A) (slots : List (Option A)) (word : List A) :
    word ∈ suffixWords row pre slots ↔ respectsSuffix row pre slots word := by
  induction slots generalizing pre word with
  | nil => simp [suffixWords,respectsSuffix]
  | cons slot slots ih =>
    cases word with
    | nil => simp [suffixWords,respectsSuffix,Finset.mem_biUnion]
    | cons x w =>
      simp only [suffixWords,respectsSuffix,Finset.mem_biUnion,Finset.mem_map,
        ih]
      constructor
      · rintro ⟨z,hz,w',hw,he⟩
        change z :: w' = x :: w at he
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact ⟨hz,hw⟩
      · exact fun h => ⟨x,h.1,w,h.2,rfl⟩

theorem suffixWords_card_le (row : List A → Finset A) (B : ℕ)
    (hRow : ∀ pre, (row pre).card ≤ B)
    (pre : List A) (slots : List (Option A)) :
    (suffixWords row pre slots).card ≤ B^abstractSlotCount slots := by
  induction slots generalizing pre with
  | nil => simp [suffixWords,abstractSlotCount]
  | cons slot slots ih =>
    let M := B^abstractSlotCount slots
    have hh : (suffixWords row pre (slot::slots)).card ≤ (lateCandidateSet row pre slot).card*M := by
      calc
        _ ≤ ∑ x ∈ lateCandidateSet row pre slot,
          ((suffixWords row (x::pre) slots).map
            ⟨List.cons x,fun _ _ h => (List.cons.inj h).2⟩).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ lateCandidateSet row pre slot, M := by
          exact Finset.sum_le_sum (fun x _ => by rw [Finset.card_map]; exact ih (x::pre))
        _ = _ := by simp
    cases slot with
    | none =>
      have hCount : abstractSlotCount (none::slots) = abstractSlotCount slots+1 := by
        simp [abstractSlotCount]
      rw [hCount,pow_succ]
      exact hh.trans ((Nat.mul_le_mul_right M (hRow pre)).trans_eq (Nat.mul_comm _ _))
    | some x => simpa [lateCandidateSet,abstractSlotCount,M] using hh

open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly MeasureTheory Set

/-- The row roster of a suffix catalogue depends on the fixed host
and the earlier labels of the enumerated word, not the random clock
sample. That quantifier is needed for this finite union bound. -/
theorem mixed_prefix_and_abstract_suffix_mass
    {H : Type*} {X : H → Type*} [∀ h, MeasurableSpace (X h)]
    {J : Type*} [Fintype J]
    (P : OutcomeLaw H) (clock : (h : H) → Measure (X h))
    (hFinite : ∀ h, IsFiniteMeasure (clock h))
    (event : (h : H) → Set (X h))
    (ok : J → H → Bool) (schedule : J → List (Option A))
    (pre : J → List A) (rows : J → H → List A → Finset A) (B : ℕ)
    (hRows : ∀ j h p, (rows j h p).card ≤ B)
    (covers : J → (h : H) → List A → Set (X h))
    (price : J → ℝ) (hPrice : ∀ j, 0 ≤ price j)
    (hCover : ∀ h ∈ P.outcomes, ∀ x ∈ event h, ∃ j, ∃ w,
      w ∈ suffixWords (rows j h) (pre j) (schedule j) ∧ x ∈ covers j h w)
    (hSupport : ∀ j h w, ∀ x ∈ covers j h w, ok j h = true)
    (hMass : ∀ j h, h ∈ P.outcomes → ok j h = true →
      ∀ w ∈ suffixWords (rows j h) (pre j) (schedule j),
        (clock h (covers j h w)).toReal ≤ price j) :
    mixedClockMass P clock event ≤
      ∑ j, prob P (ok j) * ((B:ℝ)^abstractSlotCount (schedule j) * price j) := by
  classical
  let S (j : J) (h : H) := suffixWords (rows j h) (pre j) (schedule j)
  let E (j : J) (h : H) := ⋃ w ∈ S j h, covers j h w
  apply mixed_clock_cover P clock hFinite event E ok _
  · intro h hh x hx
    obtain ⟨j,w,hw,hxw⟩ := hCover h hh x hx
    exact ⟨j,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,hxw⟩⟩⟩
  · intro j h x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨_,hxw⟩ := mem_iUnion.mp hw
    exact hSupport j h w x hxw
  · intro j h hh hok
    let : IsFiniteMeasure (clock h) := hFinite h
    calc
      _ ≤ ∑ w ∈ S j h, (clock h (covers j h w)).toReal :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ S j h, price j :=
        Finset.sum_le_sum (fun w hw => hMass j h hh hok w hw)
      _ = ((S j h).card:ℝ)*price j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast suffixWords_card_le (rows j h) B (hRows j h) (pre j) (schedule j)) (hPrice j)

end
end JSP960.TrueFourCycle

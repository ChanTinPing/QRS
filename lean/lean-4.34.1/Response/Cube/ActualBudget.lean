module

public import Response.Cube.Route
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal.Route
open Spine

def inactive (d : ℕ) : (k : ℕ) → {P // Built d k P}
  | 0 => ⟨Spine.empty,.nil⟩
  | k+1 => ⟨(inactive d k).1.extend d 0 d false,
      .cons 0 d false (by omega) (inactive d k).2⟩

variable {X : Space} {d n m : ℕ} {t : ℝ} {π : X.Ω → (row (subtree d n) m).Ω}

/-- The finite tree has no rows below depth n. Beyond it the event
is empty and its majorant can be any built path. -/
def charges (hd : 4 ≤ d) (hm : d-2 ≤ m) (lo : 0 ≤ t) (hi : t ≤ 1)
    (hπ : Draw X (row (subtree d n) m) π) : Charges X d t where
  P k i := if h : k ≤ n then (build hd hm h i).p.P else (inactive d k).1
  built k i := by
    split
    · exact (build hd hm (by assumption) i).p.valid
    · exact (inactive d k).2
  visit k i := if h : k ≤ n then π ⁻¹' (build hd hm h i).p.visits t else ∅
  mark k i _ b := if h : k ≤ n then π ⁻¹' (build hd hm h i).marked t b else ∅
  vm k i := by
    split
    · exact (Traced.visits_meas _ _).preimage hπ.measurable
    · exact MeasurableSet.empty
  mm k i _ b := by
    split
    · exact (marked_meas _ _ _).preimage hπ.measurable
    · exact MeasurableSet.empty
  cover k i := by
    by_cases h : k ≤ n
    · rw [dite_eq_left h,dite_eq_left h,hπ.measureReal_preimage
        ((build hd hm h i).p.visits_meas t).nullMeasurableSet]
      exact ((build hd hm h i).p.visits_eq t).le
    · rw [dite_eq_right h,measureReal_empty]
      exact measureReal_nonneg
  fresh k i _ b := by
    by_cases h : k ≤ n
    · let q := build hd hm h i
      rw [dite_eq_left h,dite_eq_left h,hπ.measureReal_preimage (q.marked_meas t b).nullMeasurableSet,
        hπ.measureReal_preimage (q.p.visits_meas t).nullMeasurableSet]
      exact (q.marked_mass lo hi b).le
    · rw [dite_eq_right h,dite_eq_right h,measureReal_empty,zero_mul]

abbrev rows (d n : ℕ) := row (subtree d n) (d-1)

def counter (hd : 4 ≤ d) (lo : 0 ≤ t) (hi : t ≤ 1) {π : X.Ω → (rows d n).Ω}
    (hπ : Draw X (rows d n) π) :=
  load (charges hd (by omega) lo hi hπ) (n+1)

theorem cap (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (small : t^3 ≤ 1/2)
    {π ρ : X.Ω → (rows d n).Ω} (hπ : Draw X (rows d n) π) (hρ : Draw X (rows d n) ρ)
    {B : ℝ} (large : 6 ≤ B) :
    X.μ.real {x | B-3 ≤ counter hd ht.le hi hπ x + counter hd ht.le hi hρ x} ≤
      135*(2+d*t^3)^135/B :=
  overflow_bound hd ht hi small _ _ _ large _ (fun _ h => h)

theorem two_roots (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (small : t^3 ≤ 1/2)
    (n : ℕ) {B : ℝ} (large : 6 ≤ B) :
    let X := pair (rows d n) (rows d n)
    let hπ : Draw X (rows d n) Prod.fst := measurePreserving_fst
    let hρ : Draw X (rows d n) Prod.snd := measurePreserving_snd
    X.μ.real {x | B-3 ≤ counter hd ht.le hi hπ x + counter hd ht.le hi hρ x} ≤
      135*(2+d*t^3)^135/B := by
  intro X hπ hρ
  exact cap hd ht hi small hπ hρ large

end Response.Cube.Ideal.Route

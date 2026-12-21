module

public import SATNullSchurThree
@[expose] public section

/-! Ordered rational chords and their real interpolation. -/

namespace Response.SATSign

def nullChord {K : Type*} [Field K] (a b : K×K) (x : K) : K :=
  a.2+(x-a.1)*((b.2-a.2)/(b.1-a.1))

def nullLinearGrid {K : Type*} [Field K] [LinearOrder K] (x : K) : (K×K) → List (K×K) → K
  | a, [] => a.2
  | a, b::bs => if x≤b.1 then nullChord a b x else nullLinearGrid x b bs

def nullGridOrdered {K : Type*} [LinearOrder K] : (K×K) → List (K×K) → Prop
  | _, [] => True
  | a, b::bs => a.1<b.1 ∧ a.2≤b.2 ∧ nullGridOrdered b bs

instance nullGridOrdered_decidable {K : Type*} [LinearOrder K] (a : K×K) (bs : List (K×K)) :
    Decidable (nullGridOrdered a bs) := by
  induction bs generalizing a with
  | nil => exact isTrue trivial
  | cons b bs ih =>
    letI := ih b
    unfold nullGridOrdered
    infer_instance

private theorem nullChord_mono {a b : ℝ×ℝ} (h₁ : a.1<b.1) (h₂ : a.2≤b.2) :
    Monotone (nullChord a b) := by
  intro x y h
  unfold nullChord
  exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right h _)
    (div_nonneg (sub_nonneg.mpr h₂) (sub_pos.mpr h₁).le)) _

private theorem nullChord_left (a b : ℝ×ℝ) : nullChord a b a.1 = a.2 := by
  simp [nullChord]

private theorem nullChord_right {a b : ℝ×ℝ} (h : a.1<b.1) : nullChord a b b.1 = b.2 := by
  unfold nullChord
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']
  ring

theorem nullGrid_head {a : ℝ×ℝ} {bs : List (ℝ×ℝ)} (ha : nullGridOrdered a bs) :
    nullLinearGrid a.1 a bs = a.2 := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    unfold nullGridOrdered at ha
    rw [nullLinearGrid, ite_eq_left ha.1.le, nullChord_left]

theorem nullGrid_mono {a : ℝ×ℝ} {bs : List (ℝ×ℝ)} (ha : nullGridOrdered a bs) :
    Monotone (fun x=>nullLinearGrid x a bs) := by
  induction bs generalizing a with
  | nil => exact fun _ _ _=>le_rfl
  | cons b bs ih =>
    unfold nullGridOrdered at ha
    intro x y hxy
    change nullLinearGrid x a (b::bs) ≤ nullLinearGrid y a (b::bs)
    simp only [nullLinearGrid]
    by_cases h : y≤b.1
    · rw [ite_eq_left (hxy.trans h), ite_eq_left h]
      exact nullChord_mono ha.1 ha.2.1 hxy
    rw [ite_eq_right h]
    by_cases hx : x≤b.1
    · rw [ite_eq_left hx]
      calc
        _ ≤ nullChord a b b.1 := nullChord_mono ha.1 ha.2.1 hx
        _ = nullLinearGrid b.1 b bs := (nullChord_right ha.1).trans (nullGrid_head ha.2.2).symm
        _ ≤ _ := ih ha.2.2 (le_of_not_ge h)
    rw [ite_eq_right hx]
    exact ih ha.2.2 hxy

def castNullKnot (a : ℚ×ℚ) : ℝ×ℝ := (a.1,a.2)

theorem nullGridOrdered_cast {a : ℚ×ℚ} {bs : List (ℚ×ℚ)} (ha : nullGridOrdered a bs) :
    nullGridOrdered (castNullKnot a) (bs.map castNullKnot) := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    unfold nullGridOrdered at ha
    refine ⟨?_,?_,ih ha.2.2⟩
    · change (a.1:ℝ)<(b.1:ℝ)
      exact_mod_cast ha.1
    · change (a.2:ℝ)≤(b.2:ℝ)
      exact_mod_cast ha.2.1

theorem nullLinearGrid_cast (x : ℚ) (a : ℚ×ℚ) (bs : List (ℚ×ℚ)) :
    ((nullLinearGrid x a bs : ℚ):ℝ) = nullLinearGrid (x:ℝ) (castNullKnot a) (bs.map castNullKnot) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    unfold nullLinearGrid
    by_cases h : x≤b.1
    · have h' : (x:ℝ)≤(b.1:ℝ) := by exact_mod_cast h
      simp only [ite_eq_left h, List.map_cons, castNullKnot, ite_eq_left h', nullChord]
      push_cast
      rfl
    · have h' : ¬(x:ℝ)≤(b.1:ℝ) := by exact_mod_cast h
      simpa only [ite_eq_right h, List.map_cons, castNullKnot, ite_eq_right h'] using ih b

end Response.SATSign

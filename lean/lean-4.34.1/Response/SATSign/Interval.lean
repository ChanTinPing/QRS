module

public import Response.SATSign.GridCore
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
Outward rounding on an integer grid. A pair of endpoints does not assert
nonemptiness. Every soundness lemma supplies containment as a proposition
over the mathematical real value being enclosed.
-/
namespace Response.SATSign

/-- Do not use floating-point division for comparison with the grid. -/
def Box.Holds (I : Box) (d : ℤ) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ (d : ℝ) * x ∧ (d : ℝ) * x ≤ (I.hi : ℝ)

theorem floor_le_div (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  apply (le_div_iff₀ hb').2
  exact_mod_cast floor_mul_le a hb

theorem div_le_ceil (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  apply (div_le_iff₀ hb').2
  exact_mod_cast le_ceil_mul a hb

theorem div_sub_one_lt_floor (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℤ) : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h : (a : ℝ) / (b : ℝ) < ((a / b : ℤ) : ℝ) + 1 :=
    (div_lt_iff₀ hb').2 (by exact_mod_cast lt_floor_succ_mul a hb)
  linarith

theorem Box.holds_add {I J : Box} {d : ℤ} {x y : ℝ}
    (hx : I.Holds d x) (hy : J.Holds d y) : (I.add J).Holds d (x + y) := by
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  simp only [Box.Holds, Box.add, Int.cast_add]
  constructor <;> linarith [mul_add (d : ℝ) x y]

theorem Box.holds_neg {I : Box} {d : ℤ} {x : ℝ}
    (hx : I.Holds d x) : I.neg.Holds d (-x) := by
  obtain ⟨hx₁, hx₂⟩ := hx
  simp only [Box.Holds, Box.neg, Int.cast_neg, mul_neg]
  exact ⟨neg_le_neg hx₂, neg_le_neg hx₁⟩

theorem Box.holds_scale {I : Box} {a d : ℤ} {x : ℝ}
    (hx : I.Holds d x) : (I.scale a).Holds d ((a : ℝ) * x) := by
  obtain ⟨hx₁,hx₂⟩ := hx
  unfold Box.scale
  split_ifs with h
  · have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    simpa only [Box.Holds, Int.cast_mul, mul_left_comm (d : ℝ) (a : ℝ) x] using
      And.intro (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ ha)
  · have ha : (a : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge h) : a ≤ 0)
    simpa only [Box.Holds, Int.cast_mul, mul_left_comm (d : ℝ) (a : ℝ) x] using
      And.intro (mul_le_mul_of_nonpos_left hx₂ ha) (mul_le_mul_of_nonpos_left hx₁ ha)

theorem Box.holds_rescale {I : Box} {d e : ℤ} {x : ℝ}
    (hd : 0 < d) (he : 0 ≤ e) (hx : I.Holds d x) : (I.rescale d e).Holds e x := by
  obtain ⟨hx₁,hx₂⟩ := hx
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have he' : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  constructor
  · refine (floor_le_div (I.lo * e) hd).trans ((div_le_iff₀ hd').2 ?_)
    rw [Int.cast_mul]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right hx₁ he'
  · refine ((le_div_iff₀ hd').2 ?_).trans (div_le_ceil (I.hi * e) hd)
    rw [Int.cast_mul]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right hx₂ he'

private theorem prod_lower (a b c f x y : ℝ) (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hf : y ≤ f) :
    min (min (a*c) (a*f)) (min (b*c) (b*f)) ≤ x*y := by
  have h₁ : min (a*c) (a*f) ≤ a*y := by
    by_cases h : 0 ≤ a
    · exact min_le_left _ _ |>.trans (mul_le_mul_of_nonneg_left hc h)
    · exact min_le_right _ _ |>.trans (mul_le_mul_of_nonpos_left hf (le_of_lt (lt_of_not_ge h)))
  have h₂ : min (b*c) (b*f) ≤ b*y := by
    by_cases h : 0 ≤ b
    · exact min_le_left _ _ |>.trans (mul_le_mul_of_nonneg_left hc h)
    · exact min_le_right _ _ |>.trans (mul_le_mul_of_nonpos_left hf (le_of_lt (lt_of_not_ge h)))
  by_cases h : 0 ≤ y
  · exact (min_le_left _ _).trans (h₁.trans (mul_le_mul_of_nonneg_right ha h))
  · exact (min_le_right _ _).trans (h₂.trans (mul_le_mul_of_nonpos_right hb (le_of_lt (lt_of_not_ge h))))

private theorem prod_upper (a b c f x y : ℝ) (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hf : y ≤ f) :
    x*y ≤ max (max (a*c) (a*f)) (max (b*c) (b*f)) := by
  have h₁ : a*y ≤ max (a*c) (a*f) := by
    by_cases h : 0 ≤ a
    · exact (mul_le_mul_of_nonneg_left hf h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hc (le_of_lt (lt_of_not_ge h))).trans (le_max_left _ _)
  have h₂ : b*y ≤ max (b*c) (b*f) := by
    by_cases h : 0 ≤ b
    · exact (mul_le_mul_of_nonneg_left hf h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hc (le_of_lt (lt_of_not_ge h))).trans (le_max_left _ _)
  by_cases h : 0 ≤ y
  · exact (mul_le_mul_of_nonneg_right hb h).trans (h₂.trans (le_max_right _ _))
  · exact (mul_le_mul_of_nonpos_right ha (le_of_lt (lt_of_not_ge h))).trans (h₁.trans (le_max_left _ _))

theorem Box.holds_mul {I J : Box} {d e : ℤ} {x y : ℝ}
    (hx : I.Holds d x) (hy : J.Holds e y) : (I.mul J).Holds (d*e) (x*y) := by
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  rw [Box.Holds]
  simp only [Box.mul, Int.cast_min, Int.cast_max, Int.cast_mul]
  have h : (d : ℝ) * (e : ℝ) * (x * y) = ((d : ℝ) * x) * ((e : ℝ) * y) := by ring
  rw [h]
  exact ⟨prod_lower _ _ _ _ _ _ hx₁ hx₂ hy₁ hy₂, prod_upper _ _ _ _ _ _ hx₁ hx₂ hy₁ hy₂⟩

end Response.SATSign

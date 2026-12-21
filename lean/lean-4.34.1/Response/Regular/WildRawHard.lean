module

public import Response.Regular.CappedSoftRow
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] {H J : Labels C → Labels C → ℝ}
variable {t : ℝ} {μ : Labels C → ℝ}

theorem wild_raw_hard (s : PortSupport H J μ) (ht : 0 < t) (hb : t ≤ 1/10^20)
    (c : ∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C)))
    (hk : 1 < (Fintype.card C:ℝ))
    {a : Labels C} (soft : hardPair a = false) (b : Labels C) (hard : hardPair b = true) :
    let m := rawRow (cappedTable H J t) H J μ (tinyRow H) a
    let y := J a b*out H b
    (1-1/10^20)*y ≤ m b ∧ m b ≤ (1+1/10^20)*y := by
  intro m y
  have g := capped_budget ht (by linarith : t ≤ 1/2) s.sym s.js c
  have np : tinyRow H a = false → 0 < out H a := by
    intro w
    simp only [tinyRow,decide_eq_false_iff_not,not_lt] at w
    exact lt_of_lt_of_le (by unfold tiny; have := sub_pos.mpr hk; positivity) w
  have nn : 0 ≤ y := mul_nonneg (s.jp a b) (out_nn s.hx _)
  have r : m b = if tinyRow H a then y else
      (out H a*y) * tilt t (H a b) (out H a*y) / out H a := by
    rw [show m b = _ from raw_row s g a b np]
    simp only [cappedTable,productTable,soft,hard,cappedGauge,Bool.false_or,↓reduceIte,
      gauge,y,mul_left_comm (out H a)]
  rw [r]
  split
  · constructor <;> linarith only [nn]
  next e =>
    have v := np (Bool.eq_false_iff.mpr e)
    obtain ⟨l,u⟩ := tilt_range ht.le (s.hx a b) (mul_nonneg v.le nn)
    rw [mul_assoc,mul_div_cancel_left₀ _ v.ne']
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l nn,mul_le_mul_of_nonneg_left hb nn]
    · linarith only [mul_le_mul_of_nonneg_left u nn,mul_le_mul_of_nonneg_left hb nn]

end Response.Regular

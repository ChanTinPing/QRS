module

public import Response.Regular.RawRow
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] {H J : Labels C → Labels C → ℝ}
variable {t ε : ℝ} {μ : Labels C → ℝ}

theorem capped_soft_row (s : PortSupport H J μ) (ht : 0 < t) (hb : t ≤ 1/2)
    (c : ∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C)))
    (hk : 1 < (Fintype.card C:ℝ)) (he : 0 ≤ ε)
    {a : Labels C} (soft : hardPair a = false)
    (small : ∀ b, J a b * out H a ≤ ε * softCut (Fintype.card C)) :
    let m := rawRow (cappedTable H J t) H J μ (tinyRow H) a
    let y := fun b => J a b * out H b
    (∀ b, hardPair b = true → y b / 2 ≤ m b) ∧
    ∀ S : Finset (Labels C), (∑ b ∈ S, |m b-y b|) ≤
      3*√(∑ b ∈ S, y b)*√(rowError H J a) + 2*ε*rowError H J a := by
  intro m y
  have g := capped_budget ht hb s.sym s.js c
  have np : tinyRow H a = false → 0 < out H a := by
    intro w
    simp only [tinyRow,decide_eq_false_iff_not,not_lt] at w
    exact lt_of_lt_of_le (by unfold tiny; have := sub_pos.mpr hk; positivity) w
  have r (b) : m b = if tinyRow H a then y b else
      cappedGauge t (H a b) (out H a*y b) (out H a*softCut (Fintype.card C))
        (out H b*softCut (Fintype.card C)) false (hardPair b) / out H a := by
    rw [show m b = _ from raw_row s g a b np]
    simp only [cappedTable,productTable,soft,y,mul_left_comm (out H a)]
  have nn (b) : 0 ≤ y b := mul_nonneg (s.jp a b) (out_nn s.hx _)
  constructor
  · intro b h
    rw [r,h]
    split
    · linarith [nn b]
    next e =>
      have v := np (Bool.eq_false_iff.mpr e)
      have lo := (tilt_range ht.le (s.hx a b) (mul_nonneg v.le (nn b))).1
      simp only [cappedGauge,Bool.false_or,↓reduceIte,gauge]
      rw [le_div_iff₀ v]
      linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ tilt t (H a b) (out H a*y b)
        by linarith) (mul_nonneg v.le (nn b))]
  · intro S
    apply restricted_correction S (fun b => H a b/out H a) y m he nn
    intro b
    rw [r]
    split
    · rw [sub_self,abs_zero]; positivity
    next e =>
      have v := c a b
      rw [show productTable J (out H) a b = out H a*y b by unfold y productTable; ring] at v
      refine scaled_soft_correction (np (Bool.eq_false_iff.mpr e)) v he ?_ ht.le hb _
      unfold y
      linarith only [mul_le_mul_of_nonneg_right (small b) (out_nn s.hx b)]

end Response.Regular

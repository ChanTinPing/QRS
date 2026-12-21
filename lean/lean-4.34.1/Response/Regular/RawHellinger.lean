module

public import Response.Regular.FullNormalizer
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] {H J : Labels C → Labels C → ℝ}
variable {μ : Labels C → ℝ} {t : ℝ}

theorem raw_hellinger (s : PortSupport H J μ) (ht : 0 < t) (hb : t ≤ 1/2)
    (c : ∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C)))
    (a : Labels C) (pos : tinyRow H a = false → 0 < out H a) :
    let m := rawRow (cappedTable H J t) H J μ (tinyRow H) a
    let y := fun b => J a b * out H b
    distSq m y ≤ rowError H J a := by
  intro m y
  have g := capped_budget ht hb s.sym s.js c
  refine Finset.sum_le_sum fun b _ => ?_
  have h := raw_row (rare := tinyRow H) s g a b pos
  change (√(rawRow (cappedTable H J t) H J μ (tinyRow H) a b) - √(J a b*out H b))^2 ≤ _
  rw [h]
  split
  next => simp only [sub_self,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
  next u =>
    have r := pos (Bool.eq_false_iff.mpr u)
    have e : productTable J (out H) a b / out H a = J a b*out H b := by
      unfold productTable; field_simp
    have n : 0 ≤ cappedTable H J t a b := (cappedGauge_bounds ht.le hb (c a b) (hardPair a) (hardPair b)).1
    rw [← e,sqrt_div n,
      sqrt_div (c a b).reference,sqrt_div (s.hx a b),← sub_div,← sub_div,div_pow,div_pow]
    exact div_le_div_of_nonneg_right
      (cappedGauge_distance ht.le hb (c a b) (hardPair a) (hardPair b)) (sq_nonneg _)

theorem normalized_hellinger (s : PortSupport H J μ) (ht : 0 < t) (hb : t ≤ 1/2)
    (c : ∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C)))
    (a : Labels C) (pos : tinyRow H a = false → 0 < out H a) :
    let m := rawRow (cappedTable H J t) H J μ (tinyRow H) a
    let y := fun b => J a b * out H b
    0 < (∑ b, m b) → 1/16 ≤ (∑ b, y b) →
      distSq (normalized m) (normalized y) ≤ 64*rowError H J a := by
  intro m y pm py
  have n : ∀ b, 0 ≤ y b := fun b => mul_nonneg (s.jp _ _) (out_nn s.hx _)
  have h := normalization m y (raw_profile s ht hb c a pos).1 n pm (by linarith)
  have d : 0 ≤ distSq (normalized m) (normalized y) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right py d,h,raw_hellinger s ht hb c a pos]

end Response.Regular

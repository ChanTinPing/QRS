module

public import Response.Regular.RawHardLine
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {H : Labels C → Labels C → ℝ}
variable {p q t : ℝ} {μ : Labels C → ℝ}

theorem full_normalizer (hp : 0 ≤ p) (hl : p < 1) (hq : 1/2 ≤ q)
    (ht : 0 < t) (hb : t ≤ 1/2)
    (unit : ∑ a, out H a = 1)
    (rows : ∀ i, (∑ j, out H (i,j)) ≤ 1/8)
    (cols : ∀ i, (∑ j, out H (j,i)) ≤ 1/8)
    (a : Labels C) (pos : tinyRow H a = false → 0 < out H a) :
    let J := tensor (C:=C) q p
    PortSupport H J μ →
    (∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C))) →
    t/16 ≤ budgetNorm (cappedTable H J t) H J μ (tinyRow H) a := by
  intro J s c
  obtain ⟨n,tiny,soft,_,ord⟩ := raw_profile s ht hb c a pos
  have h : t/16 ≤ 1/16 := by linarith
  cases u : hardPair a with
  | false =>
    exact h.trans (hard_normalizer a hp hl hq (out_nn s.hx) unit rows cols n
      (fun b e => (soft u b).resolve_right (by simp [e])))
  | true =>
    cases r : tinyRow H a with
    | false => exact (show t/16 ≤ t/2 by linarith).trans (ord u r).1
    | true =>
      refine h.trans (hard_normalizer a hp hl hq (out_nn s.hx) unit rows cols n ?_)
      intro b _
      change J a b * out H b / 2 ≤ rawRow (cappedTable H J t) H J μ (tinyRow H) a b
      rw [tiny r b]
      exact half_le_self (mul_nonneg (s.jp _ _) (out_nn s.hx _))

omit [DecidableEq C] in
theorem test_line {M J : Labels C → Labels C → ℝ} (l : Option C → Labels C)
    (a : Labels C) (ht : 0 < t) (P : ℝ) (pn : 0 ≤ P)
    (norm : t/16 ≤ budgetNorm M H J μ (tinyRow H) a)
    (raw : ∑ i, rawRow M H J μ (tinyRow H) a (l i) ≤ 10*P) :
    ∑ i, J a (l i) * μ (l i) * budgetFactor M H J μ (tinyRow H) a (l i) ≤ 160*P/t := by
  simp only [budgetFactor,← mul_div_assoc]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv _ (budgetNorm M H J μ (tinyRow H) a)]
  exact (div_le_div₀ (by positivity) raw (by positivity) norm).trans_eq (by field_simp; ring)

end Response.Regular

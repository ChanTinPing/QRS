module

public import Response.Regular.RawProfile
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] {H J : Labels C → Labels C → ℝ}
variable {t : ℝ} {μ : Labels C → ℝ}

def TestCaps (T J : Labels C → Labels C → ℝ) (μ : Labels C → ℝ) (P : ℝ) :=
  (∀ a b, 0 ≤ J a b * μ b * T a b) ∧
  ∀ (a : Labels C) (i : C),
    (∑ j, J a (some i,j) * μ (some i,j) * T a (some i,j)) ≤ P ∧
    (∑ j, J a (j,some i) * μ (j,some i) * T a (j,some i)) ≤ P

theorem raw_hard_line (s : PortSupport H J μ) (ht : 0 < t) (hb : t ≤ 1/2)
    (c : ∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a*softCut (Fintype.card C)) (out H b*softCut (Fintype.card C)))
    (a : Labels C) (pos : tinyRow H a = false → 0 < out H a)
    (l : Option C → Labels C) (hard : ∀ i : C, hardPair (l (some i)) = true)
    (cap : ∀ b, J a b ≤ 2)
    (hk : 0 < (Fintype.card C:ℝ))
    (cut : 16/(Fintype.card C:ℝ) ≤ softCut (Fintype.card C))
    (line : (∑ i, out H (l i)) ≤ 2/(Fintype.card C:ℝ))
    (emp : hardPair a = true → tinyRow H a = false →
      (∑ i, H a (l i)) ≤ 129/(Fintype.card C:ℝ) * out H a) :
    let m := rawRow (cappedTable H J t) H J μ (tinyRow H) a
    (∑ i, m (l i)) ≤ 10*softCut (Fintype.card C) := by
  intro m
  let k := (Fintype.card C:ℝ)
  let P := softCut (Fintype.card C)
  let y := fun b => J a b * out H b
  have ys : ∑ i, y (l i) ≤ 4/k := by
    refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (cap (l i)) (out_nn s.hx _)) ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left line (by norm_num : (0:ℝ)≤2)).trans_eq (by unfold k; ring)
  obtain ⟨_,tiny,_,soft,ord⟩ := raw_profile s ht hb c a pos
  have pn : 0 ≤ P := le_trans (by positivity) cut
  change 16/k ≤ P at cut
  simp only [div_eq_mul_inv] at cut ys
  cases u : hardPair a with
  | false =>
    refine le_trans (Finset.sum_le_sum fun i _ => soft u (l i)) ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Fintype.sum_option (f:=fun i =>
      if hardPair (l i) then (0:ℝ) else P)]
    simp only [hard,↓reduceIte,Finset.sum_const_zero,add_zero]
    change 2*(∑ i, y (l i)) + (if hardPair (l none) then 0 else P) ≤ 10*P
    split <;> linarith only [ys,cut,pn]
  | true =>
    cases r : tinyRow H a with
    | true =>
      have v : ∑ i, m (l i) = ∑ i, y (l i) := Finset.sum_congr rfl fun i _ => tiny r _
      rw [v]
      linarith only [ys,cut,pn]
    | false =>
      refine le_trans (Finset.sum_le_sum fun i _ => (ord u r).2 (l i)) ?_
      rw [Finset.sum_add_distrib]
      have e : ∑ i, H a (l i)/out H a ≤ 129/k := by
        simp only [div_eq_mul_inv,← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (emp u r) (inv_nonneg.mpr (pos r).le)).trans_eq
          (by rw [mul_assoc,mul_inv_cancel₀ (pos r).ne',mul_one,div_eq_mul_inv])
      change _ + (∑ i, y (l i)) ≤ 10*P
      rw [div_eq_mul_inv] at e
      linarith only [ys,cut,pn,e]

end Response.Regular

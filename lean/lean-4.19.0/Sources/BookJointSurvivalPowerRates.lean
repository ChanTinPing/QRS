module

public import BookJointSurvivalRelativeLimits
@[expose] public section

/-! A polynomial envelope closes uniform errors for growing roots.
All exponents and fixed constants are visible. -/

namespace JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology

theorem three_power_cost_at {x p W L β σ ε : ℝ} {b c : ℕ}
    (hx : 0 < x) (_hp : 0 ≤ p) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hp' : p ≤ x^(-β)) (hW' : W ≤ x^σ) (hL' : L ≤ x^ε) :
    p*W^b*L^c ≤ x^(-β+σ*(b:ℝ)+ε*(c:ℝ)) := by
  calc
    _ ≤ x^(-β)*(x^σ)^b*(x^ε)^c := by
      refine mul_le_mul (mul_le_mul hp' (pow_le_pow_left₀ hW hW' b)
        (pow_nonneg hW _) (Real.rpow_nonneg hx.le _))
        (pow_le_pow_left₀ hL hL' c) (pow_nonneg hL _) ?_
      exact mul_nonneg (Real.rpow_nonneg hx.le _) (pow_nonneg (Real.rpow_nonneg hx.le _) _)
    _ = _ := by rw [← Real.rpow_natCast (x^σ) b,← Real.rpow_natCast (x^ε) c,
        ← Real.rpow_mul hx.le,← Real.rpow_mul hx.le,← Real.rpow_add hx,← Real.rpow_add hx]

theorem three_power_cost_to_zero {p W L : ℕ → ℝ} {β σ ε : ℝ} {b c : ℕ}
    (hgap : σ*(b:ℝ)+ε*(c:ℝ) < β)
    (hdata : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      0 ≤ p n ∧ 0 ≤ W n ∧ 0 ≤ L n ∧
      p n ≤ (n:ℝ)^(-β) ∧ W n ≤ (n:ℝ)^σ ∧ L n ≤ (n:ℝ)^ε) :
    Tendsto (fun n => p n*(W n)^b*(L n)^c) atTop (𝓝 0) := by
  let e := β-σ*(b:ℝ)-ε*(c:ℝ)
  have he : 0 < e := by unfold e; linarith
  have hh := (tendsto_rpow_neg_atTop he).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [hdata] with n hn
    exact mul_nonneg (mul_nonneg hn.2.1 (pow_nonneg hn.2.2.1 _)) (pow_nonneg hn.2.2.2.1 _)
  · filter_upwards [hdata] with n hn
    have hq := three_power_cost_at (x := (n:ℝ)) (by exact_mod_cast hn.1) hn.2.1 hn.2.2.1
      hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2 (b := b) (c := c)
    change p n*(W n)^b*(L n)^c ≤ (n:ℝ)^(-e)
    rw [show -e = -β+σ*(b:ℝ)+ε*(c:ℝ) by unfold e; ring]
    exact hq

theorem nominal_code_cost_limit_from_power {A p W L : ℕ → ℝ}
    (K : ℝ) (_hK : 0 ≤ K) {β σ ε : ℝ} {b c : ℕ}
    (hgap : σ*(b:ℝ)+ε*(c:ℝ) < β)
    (hdata : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      0 ≤ p n ∧ 0 ≤ W n ∧ 0 ≤ L n ∧
      p n ≤ (n:ℝ)^(-β) ∧ W n ≤ (n:ℝ)^σ ∧ L n ≤ (n:ℝ)^ε)
    (hA : ∀ᶠ n in atTop, 0 ≤ A n ∧ A n ≤ K*(p n*(W n)^b*(L n)^c)) :
    Tendsto A atTop (𝓝 0) := by
  have h := (three_power_cost_to_zero hgap hdata).const_mul K
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (hA.mono (fun _ h => h.1)) (hA.mono (fun _ h => h.2))

end JSP960.BookJointSurvival.Timeline


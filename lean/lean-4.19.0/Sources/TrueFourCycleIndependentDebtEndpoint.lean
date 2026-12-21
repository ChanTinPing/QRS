module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Nonuniform deterministic envelope. The four costs are paid against
the other three factors only; no division by a potentially zero envelope. -/
theorem independent_rim_fin_four_telescope
    (a b L d : Fin 4 → ℝ)
    (ha : ∀ j, |a j|≤L j) (hb : ∀ j, |b j|≤L j)
    (hdif : ∀ j, |a j-b j|≤d j) :
    |(∏ j,a j)-(∏ j,b j)| ≤
       d 0*L 1*L 2*L 3 + L 0*d 1*L 2*L 3 +
       L 0*L 1*d 2*L 3 + L 0*L 1*L 2*d 3 := by
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  have hEq :
      a 0*a 1*a 2*a 3-b 0*b 1*b 2*b 3 =
      (a 0-b 0)*a 1*a 2*a 3 + b 0*(a 1-b 1)*a 2*a 3 +
      b 0*b 1*(a 2-b 2)*a 3 + b 0*b 1*b 2*(a 3-b 3) := by ring
  rw [hEq]
  have m4 {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ}
      (h₀ : x₀≤y₀) (h₁ : x₁≤y₁) (h₂ : x₂≤y₂) (h₃ : x₃≤y₃)
      (g₀ : 0≤x₀) (g₁ : 0≤x₁) (g₂ : 0≤x₂) (g₃ : 0≤x₃) :
      x₀*x₁*x₂*x₃ ≤ y₀*y₁*y₂*y₃ :=
    mul_le_mul (mul_le_mul (mul_le_mul h₀ h₁ g₁ (g₀.trans h₀)) h₂ g₂
      (mul_nonneg (g₀.trans h₀) (g₁.trans h₁))) h₃ g₃
      (mul_nonneg (mul_nonneg (g₀.trans h₀) (g₁.trans h₁)) (g₂.trans h₂))
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans ?_) ?_)) ?_)
  · apply add_le_add
    · simp only [abs_mul]
      exact m4 (hdif 0) (ha 1) (ha 2) (ha 3)
        (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    · simp only [abs_mul]
      exact m4 (hb 0) (hdif 1) (ha 2) (ha 3)
        (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  · simp only [abs_mul]
    exact m4 (hb 0) (hb 1) (hdif 2) (ha 3)
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  · simp only [abs_mul]
    exact m4 (hb 0) (hb 1) (hb 2) (hdif 3)
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

/-- Exact sum-level endpoint, with separate clean, nonincident, overflow
and clipped-envelope payments. All inputs can use the SAME host event;
there is no independence premise between the four losses. -/
theorem independent_rim_debt_endpoint {X : Type*} (S : Finset X)
    (a b L clean nonincident overflow : X → Fin 4 → ℝ)
    (clipped charge : X → ℝ)
    (ha : ∀ x∈S,∀ j,|a x j|≤L x j)
    (hb : ∀ x∈S,∀ j,|b x j|≤L x j)
    (hRoot : ∀ x∈S,∀ j, |a x j-b x j|≤clean x j+nonincident x j+overflow x j)
    (hPay : ∀ x∈S,
      let d := fun j=>clean x j+nonincident x j+overflow x j
      d 0*L x 1*L x 2*L x 3 + L x 0*d 1*L x 2*L x 3 +
      L x 0*L x 1*d 2*L x 3 + L x 0*L x 1*L x 2*d 3 ≤charge x) :
    (∑ x∈S,(|(∏ j,a x j)-(∏ j,b x j)|+clipped x)) ≤
      (∑ x∈S,charge x)+(∑ x∈S,clipped x) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  apply add_le_add_right
  exact (independent_rim_fin_four_telescope (a x) (b x) (L x)
    (fun j=>clean x j+nonincident x j+overflow x j)
    (ha x hx) (hb x hx) (hRoot x hx)).trans (hPay x hx)

end
end JSP960.TrueFourCycle

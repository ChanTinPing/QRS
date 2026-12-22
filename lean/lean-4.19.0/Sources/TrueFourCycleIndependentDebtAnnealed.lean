module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
open Filter

/-- The annealed nonincident/overflow terms and the common bad host
can be put under the same outer law. No conditioning on a fixed
edge-count atom, and no probability-independence assumption. -/
theorem independent_debt_weighted_bad_le {Ω : Type*}
    (S : Finset Ω) (w D C O R E : Ω → ℝ) (good : Ω → Bool)
    (B : ℝ) (hB : 0 < B) (hw : ∀ x∈S,0≤w x)
    (hN : ∀ x∈S,0≤C x+O x+R x+E x)
    (hD : ∀ x∈S, good x=true → D x≤C x+O x+R x+E x) :
    (∑ x∈S,if B < D x then w x else 0) ≤
      (∑ x∈S,if good x=false then w x else 0) +
      ((∑ x∈S,w x*C x)+(∑ x∈S,w x*O x)+
        (∑ x∈S,w x*R x)+(∑ x∈S,w x*E x))/B := by
  classical
  simp only [← Finset.sum_add_distrib, ← mul_add]
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have hn := div_nonneg (mul_nonneg (hw x hx) (hN x hx)) hB.le
  cases hBool : good x with
  | false =>
    by_cases hxB : B < D x
    · simpa only [hBool, ite_true, hxB] using le_add_of_nonneg_right hn
    · simpa only [hBool, ite_true, hxB, ite_false] using add_nonneg (hw x hx) hn
  | true =>
    by_cases hxB : B < D x
    · have hterm := (le_div_iff₀ hB).2
        (mul_le_mul_of_nonneg_left (hxB.le.trans (hD x hx hBool)) (hw x hx))
      simpa only [hBool, hxB, ite_true, Bool.true_eq_false, ite_false, zero_add] using hterm
    · simpa only [hBool, hxB, ite_false, Bool.true_eq_false, zero_add] using hn

/-- Sequence endpoint: errors are already normalized by the desired
threshold (in the application B = epsilon * n^(3/2)). -/
theorem independent_debt_tendsto_of_five_losses
    (P E₀ E₁ E₂ E₃ E₄ : ℕ → ℝ)
    (hP : ∀ᶠ n in atTop,0≤P n)
    (hdom : ∀ᶠ n in atTop, P n≤E₀ n+E₁ n+E₂ n+E₃ n+E₄ n)
    (h₀ : Tendsto E₀ atTop (nhds 0))
    (h₁ : Tendsto E₁ atTop (nhds 0))
    (h₂ : Tendsto E₂ atTop (nhds 0))
    (h₃ : Tendsto E₃ atTop (nhds 0))
    (h₄ : Tendsto E₄ atTop (nhds 0)) :
    Tendsto P atTop (nhds 0) := by
  have hs := (((h₀.add h₁).add h₂).add h₃).add h₄
  have hs' : Tendsto (fun n=>E₀ n+E₁ n+E₂ n+E₃ n+E₄ n) atTop (nhds 0) := by
    simpa using hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hs' hP hdom

end JSP960.TrueFourCycle

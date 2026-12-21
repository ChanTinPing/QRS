module

public import Response.Regular.LowSample
public import Response.Regular.PolynomialPayment
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] {n : ℕ}

theorem count (f : X → Fin (n+1) → A) {τ : A → A} (inv : Function.Involutive τ)
    {a b : ℝ} (gap : a < b) :
    ∀ᶠ N : ℕ in atTop, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (φ : E × Bool ≃ V × Fin (n+1)) (h : 0 < Fintype.card V) (s : Finset (V → X)),
      Fintype.card V = N →
      (∀ x ∈ s, (∀ i, (inducedLaw f (sample x h)).w (τ i) = (inducedLaw f (sample x h)).w i) ∧
        entropy (sample x h) - ((n+1:ℕ):ℝ)/2*entropy (inducedLaw f (sample x h)) ≤ a) →
      (∑ x ∈ s, matching τ (labels φ f x)) ≤ exp (N*b) := by
  let m := max (Fintype.card A) (Fintype.card X)
  filter_upwards [polynomial_payment gap m (n+1)] with N pay
  intro V E _ _ _ _ φ h s e prop
  subst N
  let D := ((n+1:ℕ):ℝ)*Fintype.card V + 1
  let B := D^Fintype.card A * exp (Fintype.card V*a)
  have bd : 1 ≤ D := by unfold D; exact le_add_of_nonneg_left (by positivity)
  have z : 0 ≤ B := by unfold B D; positivity
  have first : (∑ x ∈ s, matching τ (labels φ f x)) ≤
      ((Fintype.card V:ℝ)+1)^Fintype.card X * B := by
    refine histogram_sum s id _ z ?_
    intro x hx
    obtain ⟨sym,rate⟩ := prop x hx
    refine (type_bound φ f τ inv (sample x h) sym _ (sample_type x h)
      (fun _ hy => (mem_filter.mp hy).2)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left rate (by positivity))) (by positivity)
  exact first.trans ((mul_le_mul
    (pow_le_pow_right₀ (by simp : 1 ≤ (Fintype.card V:ℝ)+1) (le_max_right _ _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bd (le_max_left _ _))
      (exp_pos _).le) z (by positivity)).trans pay)

end Response.Regular.Low

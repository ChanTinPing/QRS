module

public import TrueFourCycleIndependentOffFreshDeepStripeUniformSmall
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.BookPrivateCavity
open scoped Topology Classical
noncomputable section

theorem off_fresh_exp_sub_one_linear (y : ℝ) (hy : 0≤y) (hy₁ : y≤1) :
    Real.exp y-1≤Real.exp 1*y := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  have hEq : Real.exp (-y)*Real.exp y=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [hEq] at hh
  have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy₁) hy
  nlinarith only [hh,h]

/-- A log-depth chart costs one linear relative error per visited row.
This upper bound does not square-root the small moving-stripe width
and does not multiply by the physical catalogue size. -/
theorem off_fresh_numeric_signed_relative_price
    (X ζ η₀ ρ ε : ℝ) (v : ℕ)
    (hX : 1≤X) (hζ : 0≤ζ) (hη : 0≤η₀) (hη₁ : η₀≤1)
    (hηX : η₀≤1000*X^3*ζ) (hρ₀ : 0≤ρ) (hρ : ρ≤8*X*ζ)
    (hε₀ : 0≤ε) (hε : ε≤ζ)
    (hSmall : 2*(v:ℝ)*(1050*Real.exp 1*X^3*ζ)≤1) :
    let δ := (1+6*ρ)*Real.exp η₀-1+ε
    let η := Real.exp (2*(v:ℝ)*δ)-1+2*(ρ+ε)
    0≤δ ∧ δ≤1050*Real.exp 1*X^3*ζ ∧
      0≤η ∧ η≤(2100*(v:ℝ)*(Real.exp 1)^2+18)*X^3*ζ := by
  intro δ η
  have hXP : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hX3 : X≤X^3 := by
    calc
      X = X^1 := by rw [pow_one]
      _ ≤ X^3 := pow_le_pow_right₀ hX (by norm_num)
  have hX1 : 1≤X^3 := hX.trans hX3
  have hρ' : ρ≤8*(X^3*ζ) := hρ.trans (by nlinarith only [mul_le_mul_of_nonneg_right hX3 hζ])
  have hε' : ε≤X^3*ζ := hε.trans (by simpa using mul_le_mul_of_nonneg_right hX1 hζ)
  have hδ₀ : 0≤δ := by
    have h := Real.one_le_exp hη
    have hP := mul_nonneg hρ₀ (Real.exp_pos η₀).le
    dsimp [δ]
    nlinarith only [h,hP,hε₀]
  have hδ : δ≤1050*Real.exp 1*X^3*ζ := by
    have h₁ := off_fresh_exp_sub_one_linear η₀ hη hη₁
    have h₂ := mul_le_mul_of_nonneg_left hηX (Real.exp_pos 1).le
    have h₃ := mul_le_mul (show 6*ρ≤48*(X^3*ζ) by nlinarith only [hρ'])
      (Real.exp_le_exp.mpr hη₁) (Real.exp_pos η₀).le (by positivity)
    have h₄ := mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : 0≤(1:ℝ)))
      (show 0≤X^3*ζ by positivity)
    dsimp [δ]
    nlinarith only [h₁,h₂,h₃,h₄,hε',show 0 ≤ Real.exp 1*X^3*ζ by positivity]
  have hy : 0≤2*(v:ℝ)*δ := by positivity
  have hyl : 2*(v:ℝ)*δ≤1 :=
    (mul_le_mul_of_nonneg_left hδ (by positivity)).trans hSmall
  refine ⟨hδ₀,hδ,?_,?_⟩
  · have h := Real.one_le_exp hy
    dsimp [η]
    linarith
  · have h₁ := off_fresh_exp_sub_one_linear _ hy hyl
    have h₂ := mul_le_mul_of_nonneg_left hδ (show 0≤Real.exp 1*(2*(v:ℝ)) by positivity)
    dsimp [η]
    nlinarith only [h₁,h₂,hρ',hε']

#print axioms off_fresh_numeric_signed_relative_price
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

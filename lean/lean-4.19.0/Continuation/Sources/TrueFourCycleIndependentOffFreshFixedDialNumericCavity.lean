module

public import TrueFourCycleIndependentOffFreshRelativeAtActualCut
public import TrueFourCycleIndependentOffFixedDialGoodEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open scoped Classical ENNReal BigOperators
noncomputable section

/-- The existing moving-stripe numerical smallness also suffices
for the ordinary two-sided finite cavity row. In particular one
does not weaken the relative price to a square root of ζ. -/
theorem off_fresh_fixed_dial_numeric_cavity
    (h S δ P X ζ : ℝ) (hh : 0<h) (hS : 0≤S) (hδ : 0≤δ) (hP : 0≤P)
    (hX : 1≤X) (hSX : S≤X) (hPX : P≤X) (hδζ : δ≤ζ) (hHζ : 1/h≤ζ)
    (hSmall : 3200*X^2*(1000*X^3*ζ)≤1) :
    let r := 1000*X^3*ζ
    0<r ∧ r≤1/4 ∧ degreeGateCavityError h S r δ 2 P<r ∧
      3*(8*S/h)≤1/2 := by
  intro r
  change 3200*X^2*r ≤ 1 at hSmall
  have hXp : 0<X := lt_of_lt_of_le (by norm_num) hX
  have hζ : 0<ζ := (div_pos one_pos hh).trans_le hHζ
  have hr : 0<r := by dsimp [r]; positivity
  have hX₂ : 1≤X^2 := by nlinarith only [hX,sq_nonneg (X-1)]
  have hX₃ : 1≤X^3 := by nlinarith only [mul_le_mul_of_nonneg_right hX₂ hXp.le,hX]
  have hS1 : S/h≤X*ζ := by
    rw [div_eq_mul_inv,←one_div]
    exact mul_le_mul hSX hHζ (by positivity) hXp.le
  have hrB : r≤1/4 := by
    have h := mul_le_mul_of_nonneg_right hX₂ (show 0≤3200*r by positivity)
    nlinarith only [h,hSmall]
  have hρ : 3*(8*S/h)≤1/2 := by
    have h := mul_le_mul_of_nonneg_right hX₂ (show 0≤X*ζ by positivity)
    have hR : 1000*(X*ζ)≤r := by dsimp [r]; nlinarith only [h]
    rw [mul_div_assoc]
    nlinarith only [hS1,hR,hrB]
  have hPS : P*S≤X^2 := by simpa [pow_two] using mul_le_mul hPX hSX hS (hP.trans hPX)
  have hBase : δ+2*(3*(8*S/h))+96/h ≤145*(X*ζ) := by
    have hZ := mul_le_mul_of_nonneg_right hX hζ.le
    rw [one_mul] at hZ
    have hInv : 96/h≤96*ζ := by
      rw [show 96/h=96*(1/h) by ring]
      exact mul_le_mul_of_nonneg_left hHζ (show (0:ℝ)≤96 by norm_num)
    rw [mul_div_assoc]
    nlinarith only [hδζ,hS1,hZ,hInv]
  have hB₀ : 0≤δ+2*(3*(8*S/h))+96/h := by positivity
  have hSource : (P*S)*(δ+2*(3*(8*S/h))+96/h)≤145*X^3*ζ := by
    calc
      _ ≤ X^2*(145*(X*ζ)) :=
        mul_le_mul hPS hBase hB₀ (sq_nonneg X)
      _ = _ := by ring
  have hQuad : (P*S)*(2*(400*r^2))≤r/4 := by
    have h1 := mul_le_mul_of_nonneg_right hPS (show 0≤2*(400*r^2) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hSmall hr.le
    nlinarith only [h1,h2]
  have hLast : 8*S/h≤8*X^3*ζ := by
    have h := mul_le_mul_of_nonneg_right hX₂ (show 0≤X*ζ by positivity)
    rw [mul_div_assoc]
    nlinarith only [hS1,h]
  refine ⟨hr,hrB,?_,hρ⟩
  unfold degreeGateCavityError
  have hPaid : 145*X^3*ζ + r/4 + 8*X^3*ζ<r := by
    dsimp [r]
    nlinarith only [show 0<X^3*ζ by positivity]
  nlinarith only [hSource,hQuad,hLast,hPaid]

#print axioms off_fresh_fixed_dial_numeric_cavity
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

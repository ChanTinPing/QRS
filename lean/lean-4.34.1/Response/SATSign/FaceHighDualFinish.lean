module

public import Response.SATSign.FaceHighDualActual
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

theorem actualWarningPressure_nonneg {R : ℝ} (hR : 0≤R) (Γ : ChannelLaw) :
    0≤actualWarningPressure R Γ := by
  unfold actualWarningPressure
  exact integral_nonneg fun u=>mul_nonneg (div_nonneg hR (Real.sqrt_nonneg _))
    (sub_nonneg.2 ((Real.le_sqrt u.2.property.1 u.2.property.1).2
      (by nlinarith only [mul_nonneg u.2.property.1 (sub_nonneg.2 u.2.property.2)])))

theorem actualWarningPressure_scale (Γ : ChannelLaw) (R : ℝ) :
    actualWarningPressure R Γ = R*actualWarningPressure 1 Γ := by
  unfold actualWarningPressure
  rw [←integral_const_mul]
  congr 1
  funext u
  unfold highPressure
  ring

theorem actualWarningPressure_mono (Γ : ChannelLaw) {R S : ℝ} (h : R≤S) :
    actualWarningPressure R Γ≤actualWarningPressure S Γ := by
  rw [actualWarningPressure_scale Γ R,actualWarningPressure_scale Γ S]
  exact mul_le_mul_of_nonneg_right h (actualWarningPressure_nonneg (by norm_num : (0:ℝ)≤1) Γ)

/-- True posterior pressure plus its signed moment price, with a checked
outer-curve upper bound. This is the real left-hand side of X's (9);
the rounded grid can use a slightly enlarged R. -/
theorem actualWarning_priceBracket {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (g : ι→ℝ) (n t : ι→ℕ) (w lo hi : κ→ℝ) (d : κ→ℕ)
    {P : Law} {Γ : ChannelLaw} (hCal : Calibrated P Γ) (hr : Regular P)
    {R S ε U : ℝ} (hRS : R≤S) (hε : 0≤ε)
    (hM : ∀ i∈J,(lawMoment P (d i+1))^2∈Icc (lo i) (hi i))
    (h1 : (lawMoment P 1)^2≤U)
    (hC : (∫ u,actualPriceRaw I g n t S u ∂(pushPair avoid_cont Γ Γ).toMeasure)≤
      ∫ a:UnitInterval,(1-a.val)*(highPoly J w d (1-a.val)+ε) ∂(pushScalar avoid_cont P P).toMeasure) :
    actualWarningPressure R Γ+∑ i∈I,g i*(mixed Γ (n i+1) (t i))^2
      ≤ε*U+∑ i∈J,max (w i*lo i) (w i*hi i) := by
  rw [actualPrice_decomp I g n t S hCal hr] at hC
  exact (add_le_add_left (actualWarningPressure_mono Γ hRS) _).trans
    (hC.trans (actualPrior_priceBracket J w lo hi d P hε hM h1))

#print axioms actualWarning_priceBracket
end Response.SATSign

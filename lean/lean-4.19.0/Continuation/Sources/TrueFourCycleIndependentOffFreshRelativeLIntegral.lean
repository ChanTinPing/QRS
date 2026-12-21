module

public import TrueFourCycleIndependentOffFreshExactForkIntegralOne
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

/-- Carry a relative comparison through the same bounded phase
integral. Both signs can be applied afterwards; no exchange of
absolute value with a signed sum over different charts is used. -/
theorem off_fresh_relative_lintegral_ofReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) (hA : MeasurableSet A)
    (F Q : X→ℝ) (η : ℝ) (hη₀ : 0≤η) (hη₁ : η≤1)
    (hQm : Measurable (fun x=>ENNReal.ofReal (Q x)))
    (hFin : (∫⁻ x in A,ENNReal.ofReal (Q x) ∂μ)≠⊤)
    (hRel : ∀ x∈A,|F x-Q x|≤η*Q x) :
    |(∫⁻ x in A,ENNReal.ofReal (F x) ∂μ).toReal-
        (∫⁻ x in A,ENNReal.ofReal (Q x) ∂μ).toReal|≤
      η*(∫⁻ x in A,ENNReal.ofReal (Q x) ∂μ).toReal := by
  let p := ∫⁻ x in A,ENNReal.ofReal (F x) ∂μ
  let q := ∫⁻ x in A,ENNReal.ofReal (Q x) ∂μ
  have hPlus : 0≤1+η := by linarith
  have hMinus : 0≤1-η := by linarith
  have hU : p≤ENNReal.ofReal (1+η)*q := by
    rw [←lintegral_const_mul _ hQm]
    apply setLIntegral_mono' hA
    intro x hx
    rw [←ENNReal.ofReal_mul hPlus]
    exact ENNReal.ofReal_le_ofReal (by linarith only [(abs_le.mp (hRel x hx)).2])
  have hL : ENNReal.ofReal (1-η)*q≤p := by
    rw [←lintegral_const_mul _ hQm]
    apply setLIntegral_mono' hA
    intro x hx
    rw [←ENNReal.ofReal_mul hMinus]
    exact ENNReal.ofReal_le_ofReal (by linarith only [(abs_le.mp (hRel x hx)).1])
  have hp : p≠⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin) hU
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin) hU
  have hl := ENNReal.toReal_mono hp hL
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hPlus] at hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hMinus] at hl
  apply abs_le.mpr
  constructor <;> nlinarith only [hu,hl]

#print axioms off_fresh_relative_lintegral_ofReal
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

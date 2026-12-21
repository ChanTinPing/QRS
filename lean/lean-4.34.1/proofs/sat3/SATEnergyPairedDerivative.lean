module

public import SATEnergyMeasuredClockWitness
@[expose] public section

/-!
# Exact paired derivative-energy factor of the actual variable response

The two signed updates have different denominators. Their normalized
squared derivatives combine into a scalar-prior term and one no-hit
product term before any estimate on that term. This keeps the actual
correlation between the scalar and product in reverse report analysis.
-/
noncomputable section
namespace Response.SATModel.EnergyBridge

theorem actualField_sub_U_rational {A D : ℝ}
    (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) :
    1-fieldU A D = fieldV A D+A*(1-fieldV A D) := by
  have hn := (physical_fieldW_pos hA hD).ne'
  unfold fieldU fieldV
  field_simp [hn]
  unfold fieldW
  ring

theorem pairedDerivative_algebra {U V C A b x : ℝ}
    (hU : U≠1) (hV : V≠1) (hM : 1-x*b≠0) (hR : 1-x*b*V≠0)
    (hUC : C=1-U-V) (hUV : 1-U=V+A*(1-V)) :
    let t := x*b
    let R := 1-t*V
    let Fp := (U+t*C)/R
    let Fm := (1-t)*V/R
    let Dp := b*(1-U)*(1-V)/R^2
    let Dm := -b*V*(1-V)/R^2
    (1-x)*(Dp^2/(1-Fp)+Dm^2/(1-Fm)) =
      (1-x)*b^2/(1-t)*(V*(1-V)/R^2+A*((1-V)/R)^3) := by
  dsimp only
  have hP : 1-(U+x*b*C)/(1-x*b*V) = (1-U)*(1-x*b)/(1-x*b*V) := by
    rw [hUC]
    field_simp [hR]
    ring
  have hN : 1-(1-x*b)*V/(1-x*b*V) = (1-V)/(1-x*b*V) := by
    field_simp [hR]
    ring
  have hU' : 1-U≠0 := sub_ne_zero.mpr hU.symm
  have hV' : 1-V≠0 := sub_ne_zero.mpr hV.symm
  have heP : (b*(1-U)*(1-V)/(1-x*b*V)^2)^2/((1-U)*(1-x*b)/(1-x*b*V)) =
      b^2*(1-U)*(1-V)^2/((1-x*b)*(1-x*b*V)^3) := by field_simp [hR,hM,hU']
  have heN : (-b*V*(1-V)/(1-x*b*V)^2)^2/((1-V)/(1-x*b*V)) =
      b^2*V^2*(1-V)/(1-x*b*V)^3 := by field_simp [hR,hV']
  rw [hP,hN,heP,heN,hUV]
  field_simp [hR,hM]
  ring

#print axioms actualField_sub_U_rational
#print axioms pairedDerivative_algebra
end Response.SATModel.EnergyBridge

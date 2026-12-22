module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedIncidence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section

def degreeGateStateFactor (k : ℝ) (X : ℝ→ℝ) (a : ℝ) : ℝ := (1-a*k)*Real.exp (X a)

def degreeGateStateFactorD (k : ℝ) (X X₁ : ℝ→ℝ) (a : ℝ) : ℝ :=
  Real.exp (X a)*((1-a*k)*X₁ a-k)

def degreeGateStateFactorDD (k : ℝ) (X X₁ X₂ : ℝ→ℝ) (a : ℝ) : ℝ :=
  Real.exp (X a)*((1-a*k)*(X₂ a+(X₁ a)^2)-2*k*X₁ a)

def degreeGateStateFactorDDD (k : ℝ) (X X₁ X₂ X₃ : ℝ→ℝ) (a : ℝ) : ℝ :=
  Real.exp (X a)*((1-a*k)*(X₃ a+3*X₁ a*X₂ a+(X₁ a)^3)-3*k*(X₂ a+(X₁ a)^2))

theorem degree_gate_state_factor_first (k a : ℝ) (X X₁ : ℝ→ℝ)
    (hX : HasDerivAt X (X₁ a) a) :
    HasDerivAt (degreeGateStateFactor k X) (degreeGateStateFactorD k X X₁ a) a := by
  have hK := (hasDerivAt_const a (1:ℝ)).sub ((hasDerivAt_id a).mul_const k)
  have H := hK.mul hX.exp
  convert H using 1
  · rfl
  simp [degreeGateStateFactorD]
  ring

theorem degree_gate_state_factor_second (k a : ℝ) (X X₁ X₂ : ℝ→ℝ)
    (hX : HasDerivAt X (X₁ a) a) (h1 : HasDerivAt X₁ (X₂ a) a) :
    HasDerivAt (degreeGateStateFactorD k X X₁) (degreeGateStateFactorDD k X X₁ X₂ a) a := by
  have hK := (hasDerivAt_const a (1:ℝ)).sub ((hasDerivAt_id a).mul_const k)
  have hB := (hK.mul h1).sub_const k
  have H := hX.exp.mul hB
  convert H using 1
  · rfl
  simp [degreeGateStateFactorDD]
  ring

theorem degree_gate_state_factor_third (k a : ℝ) (X X₁ X₂ X₃ : ℝ→ℝ)
    (hX : HasDerivAt X (X₁ a) a) (h1 : HasDerivAt X₁ (X₂ a) a) (h2 : HasDerivAt X₂ (X₃ a) a) :
    HasDerivAt (degreeGateStateFactorDD k X X₁ X₂) (degreeGateStateFactorDDD k X X₁ X₂ X₃ a) a := by
  have hK := (hasDerivAt_const a (1:ℝ)).sub ((hasDerivAt_id a).mul_const k)
  have hB := (hK.mul (h2.add (h1.pow 2))).sub (h1.const_mul (2*k))
  have H := hX.exp.mul hB
  convert H using 1
  · rfl
  simp [degreeGateStateFactorDDD]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

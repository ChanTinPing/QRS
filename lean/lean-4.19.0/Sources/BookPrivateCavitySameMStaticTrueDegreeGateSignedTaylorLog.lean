module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTaylorExp
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section

def degreeGateLogDenom (I : ℝ→ℝ) (a : ℝ) := -Real.log (1-I a)
def degreeGateLogDenomD (I J : ℝ→ℝ) (a : ℝ) := J a/(1-I a)
def degreeGateLogDenomDD (I J K : ℝ→ℝ) (a : ℝ) := K a/(1-I a) + (J a)^2/(1-I a)^2
def degreeGateLogDenomDDD (I J K L : ℝ→ℝ) (a : ℝ) :=
  L a/(1-I a) + 3*(J a)*(K a)/(1-I a)^2 + 2*(J a)^3/(1-I a)^3

theorem degree_gate_logdenom_first (I J : ℝ→ℝ) (a : ℝ)
    (h : HasDerivAt I (J a) a) (hNe : 1-I a≠0) :
    HasDerivAt (degreeGateLogDenom I) (degreeGateLogDenomD I J a) a := by
  have H := (((hasDerivAt_const a (1:ℝ)).sub h).log hNe).neg
  convert H using 1
  · rfl
  simp [degreeGateLogDenomD,neg_div]

theorem degree_gate_logdenom_second (I J K : ℝ→ℝ) (a : ℝ)
    (h : HasDerivAt I (J a) a) (hJ : HasDerivAt J (K a) a) (hNe : 1-I a≠0) :
    HasDerivAt (degreeGateLogDenomD I J) (degreeGateLogDenomDD I J K a) a := by
  have H := hJ.div ((hasDerivAt_const a (1:ℝ)).sub h) hNe
  convert H using 1
  · rfl
  simp only [degreeGateLogDenomDD,Pi.sub_apply,zero_sub]
  field_simp [hNe]
  ring

theorem degree_gate_logdenom_third (I J K L : ℝ→ℝ) (a : ℝ)
    (h : HasDerivAt I (J a) a) (hJ : HasDerivAt J (K a) a) (hK : HasDerivAt K (L a) a)
    (hNe : 1-I a≠0) :
    HasDerivAt (degreeGateLogDenomDD I J K) (degreeGateLogDenomDDD I J K L a) a := by
  have hb := (hasDerivAt_const a (1:ℝ)).sub h
  have H := (hK.div hb hNe).add ((hJ.pow 2).div (hb.pow 2) (pow_ne_zero _ hNe))
  convert H using 1
  · rfl
  simp only [degreeGateLogDenomDDD,Pi.pow_apply,Pi.sub_apply,zero_sub]
  field_simp [hNe]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

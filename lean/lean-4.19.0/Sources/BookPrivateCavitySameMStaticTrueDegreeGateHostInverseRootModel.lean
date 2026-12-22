module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualLimitBound
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real
noncomputable section
theorem degree_gate_model_q_le_inverse_sqrt {h : ℝ} (hh : 0<h) :
    degreeGateModelQ h 1≤(√h)⁻¹ := by
  have hq : 0≤degreeGateModelQ h 1 := Real.exp_nonneg _
  have hz : 0≤(√h)⁻¹ := by positivity
  apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) hz
  have hQ2 : (degreeGateModelQ h 1)^2=(1+2*h)⁻¹ := by
    unfold degreeGateModelQ
    rw [←Real.exp_natCast_mul]
    norm_num
    rw [show -(2*(log (1+2*h)/2))= -(log (1+2*h)) by ring,Real.exp_neg,Real.exp_log (by positivity)]
  rw [hQ2,inv_pow,sq_sqrt hh.le]
  exact inv_anti₀ hh (by linarith)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

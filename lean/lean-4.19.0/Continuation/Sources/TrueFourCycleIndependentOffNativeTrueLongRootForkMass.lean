module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkSignedClock
public import BookPrivateCavitySameMStaticTrueDegreeGateForkIntegral
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Normalizing the l+r arm letters exactly cancels the h^{-(l+r)}
in the native clock price. The seam is not included in this power. -/
theorem off_native_true_root_fork_mass_scaled (h : ℝ) (hh : 0<h) (l r : ℕ) :
    let S := Real.log (1+2*h)/2
    h^(l+r)*((-1:ℝ)^(l+r)*degreeGateForkMass h l r 0 1)=
      offNativeSignedArm S l*offNativeSignedArm S r := by
  intro S
  have hS : h * (degreeGatePriorityPrimitive h 1) = S := by
    unfold degreeGatePriorityPrimitive S
    simp only [mul_one]
    field_simp [hh.ne']
    ring
  rw [degreeGateForkMass, degree_gate_chain_mass_closed h hh l 1 (by norm_num),
    degree_gate_chain_mass_closed h hh r 1 (by norm_num)]
  unfold offNativeSignedArm
  rw [pow_add h, pow_add (-1:ℝ)]
  have hNeg : h * ((-1:ℝ) * degreeGatePriorityPrimitive h 1) = -S := by
    rw [←hS]
    ring
  rw [←hNeg]
  simp only [mul_pow]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

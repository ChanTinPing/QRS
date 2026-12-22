module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset NormedSpace
open scoped Classical BigOperators ENNReal
noncomputable section
variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq E]

def degreeGateMixedLiftRing :
    ((E→ℝ)→L[ℝ] (E→ℝ)) →+* (DegreeGateMixed E T→L[ℝ] DegreeGateMixed E T) where
  toFun := degreeGateMixedLift
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro X
    funext e
    apply PiLp.ext
    intro t
    simp [degree_gate_mixed_lift_apply]
  map_one' := by
    apply ContinuousLinearMap.ext
    intro X
    funext e
    apply PiLp.ext
    intro t
    simp [degree_gate_mixed_lift_apply]
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro X
    funext e
    apply PiLp.ext
    intro t
    simp [degree_gate_mixed_lift_apply]
  map_mul' A B := by
    apply ContinuousLinearMap.ext
    intro X
    funext e
    apply PiLp.ext
    intro t
    simp [degree_gate_mixed_lift_apply]

theorem degree_gate_mixed_lift_continuous :
    Continuous (degreeGateMixedLiftRing (E:=E) (T:=T)) := by
  apply (show LipschitzWith 1 (degreeGateMixedLiftRing (E:=E) (T:=T)) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [dist_eq_norm, dist_eq_norm,←map_sub]
  change ‖degreeGateMixedLift (T:=T) (A-B)‖ ≤ (↑(1 : NNReal) : ℝ) * ‖A-B‖
  simpa only [NNReal.coe_one,one_mul] using (degree_gate_mixed_lift_opNorm (T:=T) (A-B))

theorem degree_gate_mixed_lift_smul (A : (E→ℝ)→L[ℝ] (E→ℝ)) (x : ℝ) :
    (degreeGateMixedLift (x • A) : DegreeGateMixed E T→L[ℝ] DegreeGateMixed E T)=
      x • degreeGateMixedLift A := by
  apply ContinuousLinearMap.ext
  intro X
  funext e
  apply PiLp.ext
  intro t
  simp [degree_gate_mixed_lift_apply]

theorem degree_gate_mixed_lift_semigroup (A : (E→ℝ)→L[ℝ] (E→ℝ)) (s : ℝ) :
    ‖exp (s • (degreeGateMixedLift A : DegreeGateMixed E T→L[ℝ] DegreeGateMixed E T))‖ ≤
      ‖exp (s • A)‖ := by
  let : NormedAlgebra ℚ ((E → ℝ) →L[ℝ] (E → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (DegreeGateMixed E T →L[ℝ] DegreeGateMixed E T) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have H := map_exp (degreeGateMixedLiftRing (E:=E) (T:=T))
    degree_gate_mixed_lift_continuous (s • A)
  change degreeGateMixedLift (T:=T) (exp (s • A)) = exp (degreeGateMixedLift (T:=T) (s • A)) at H
  rw [degree_gate_mixed_lift_smul] at H
  rw [←H]
  exact degree_gate_mixed_lift_opNorm _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

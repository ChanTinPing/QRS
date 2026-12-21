module

public import TrueFourCycleIndependentOffFreshSignedClockRectangle
public import TrueFourCycleIndependentOffFreshLongCellsTotal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

/-- Fixed-label ordered arm sum followed by k=j+1 genuinely shared
trunk clocks. The scalar weight outside the integral is the same
for every length in this rectangle, after the host-count replacement. -/
theorem off_fresh_native_nonempty_homogeneous_rect
    (h : ℝ) (hh : 0<h) (K J : ℕ)
    (hS : 0≤h*degreeGatePriorityPrimitive h 1) :
    let S := h*degreeGatePriorityPrimitive h 1
    (∑ j∈range K,∑ m∈range J,∑ l∈range (m+1),
      (2:ℝ)^j*h^(j+1+m) * offFreshSectorHomogeneous h (j+1+l) (j+1+(m-l)) (j+1)) =
      degreeGateModelQ h 1 *
        (∫ u in (0:ℝ)..S, (-offFreshArmTaylor K (S-u))*offFreshArmTaylor J u) := by
  intro S
  rw [off_fresh_signed_clock_rect_eq S hS,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp_rw [mul_assoc ((2:ℝ)^j)]
  rw [←Finset.mul_sum,off_fresh_native_homogeneous_split h hh m (j+1)]
  have hSig : (2:ℝ)^j*(-1:ℝ)^(j+1) = -((-2:ℝ)^j) := by
    rw [pow_succ,show (-2:ℝ)=2*(-1) by norm_num,mul_pow]
    ring
  have hArm : (-2*h*degreeGatePriorityPrimitive h 1)^m = (-2:ℝ)^m*S^m := by
    rw [show -2*h*degreeGatePriorityPrimitive h 1 = -2*S by dsimp [S]; ring,mul_pow]
  rw [hArm,show j+1+m=j+m+1 by omega]
  unfold offFreshDividedPower
  change _ = degreeGateModelQ h 1 * (-((-2:ℝ)^j) * (-2:ℝ)^m *
      (S^(j+m+1)/(Nat.factorial (j+m+1):ℝ)))
  rw [show h*degreeGatePriorityPrimitive h 1=S by rfl]
  rw [show S^(j+m+1)=S^m*S^(j+1) by
    rw [←pow_add]; congr 1; omega]
  linear_combination
    (degreeGateModelQ h 1 * (-2:ℝ)^m*S^m*S^(j+1)/(Nat.factorial (j+m+1):ℝ))*hSig

/-- Signed long-trunk contribution of two finite rectangles, using
j0 short arm lengths subtracted before the exponential estimate. -/
theorem off_fresh_native_nonempty_homogeneous_long
    (h P : ℝ) (hh : 0<h) (hP : 0≤P) (K J j0 : ℕ)
    (hS : 0≤ h*degreeGatePriorityPrimitive h 1)
    (hQ : 0≤degreeGateModelQ h 1)
    (hShort : ∀ u∈Icc 0 (h*degreeGatePriorityPrimitive h 1),
      |offFreshArmTaylor j0 u|≤P) :
    let S := h*degreeGatePriorityPrimitive h 1
    let dA := (1/2:ℝ)^J*Real.exp (4*S)
    let dT := (1/2:ℝ)^K*Real.exp (4*S)
    |(∑ j∈range K,∑ m∈range J,∑ l∈range (m+1),
      (2:ℝ)^j*h^(j+1+m) * offFreshSectorHomogeneous h (j+1+l) (j+1+(m-l)) (j+1)) -
      (∑ j∈range K,∑ m∈range j0,∑ l∈range (m+1),
      (2:ℝ)^j*h^(j+1+m) * offFreshSectorHomogeneous h (j+1+l) (j+1+(m-l)) (j+1))| ≤
      degreeGateModelQ h 1*((1+P)/2+dA/2+S*dT*(1+dA+P)) := by
  intro S dA dT
  rw [off_fresh_native_nonempty_homogeneous_rect h hh K J hS,
    off_fresh_native_nonempty_homogeneous_rect h hh K j0 hS,
    ←mul_sub,abs_mul,abs_of_nonneg hQ]
  have hK : Continuous (fun u : ℝ => offFreshArmTaylor K (S-u)) :=
    (off_fresh_arm_taylor_continuous K).comp (continuous_const.sub continuous_id)
  have h1 : Continuous (fun u=> -offFreshArmTaylor K (S-u)*offFreshArmTaylor J u) :=
    hK.neg.mul (off_fresh_arm_taylor_continuous _)
  have h2 : Continuous (fun u=> -offFreshArmTaylor K (S-u)*offFreshArmTaylor j0 u) :=
    hK.neg.mul (off_fresh_arm_taylor_continuous _)
  rw [←intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  simp_rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (off_fresh_signed_finite_both_clock_truncations
    S P hS hP j0 J K hShort) hQ

#print axioms off_fresh_native_nonempty_homogeneous_rect
#print axioms off_fresh_native_nonempty_homogeneous_long
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

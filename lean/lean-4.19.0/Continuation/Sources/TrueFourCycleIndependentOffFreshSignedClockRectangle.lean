module

public import TrueFourCycleIndependentOffFreshClockConvolution
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

set_option maxHeartbeats 1100000 in
/-- The finite rectangle of native log depths gives an exact
convolution: the minus is the signed last common birth, and
the total power j+m+1 counts that birth once. -/
theorem off_fresh_signed_clock_rect_eq
    (S : ℝ) (hS : 0≤S) (K J : ℕ) :
    (∫ u in (0:ℝ)..S,(-offFreshArmTaylor K (S-u))*offFreshArmTaylor J u) =
      ∑ j∈range K,∑ m∈range J,
        (-((-2:ℝ)^j)) * (-2:ℝ)^m * offFreshDividedPower (j+m+1) S := by
  let f (j m : ℕ) (u : ℝ) :=
    (-((-2:ℝ)^j)) * (-2:ℝ)^m *
      (offFreshDividedPower j (S-u)*offFreshDividedPower m u)
  have hFun : (fun u=> (-offFreshArmTaylor K (S-u))*offFreshArmTaylor J u) =
      fun u=>∑ j∈range K,∑ m∈range J,f j m u := by
    funext u
    unfold offFreshArmTaylor
    rw [←Finset.sum_neg_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold f offFreshDividedPower
    rw [mul_pow,mul_pow]
    ring
  have hf (j m : ℕ) : Continuous (f j m) := by
    have h₁ : Continuous (fun u=> offFreshDividedPower j (S-u)) :=
      (off_fresh_divided_power_continuous j).comp (continuous_const.sub continuous_id)
    have h₂ : Continuous (offFreshDividedPower m) := off_fresh_divided_power_continuous m
    dsimp [f]
    fun_prop
  change (∫ u in (0:ℝ)..S,(-offFreshArmTaylor K (S-u))*offFreshArmTaylor J u)=_
  rw [hFun,intervalIntegral.integral_finset_sum (fun j _ =>
    (continuous_finset_sum _ (fun m _=>hf j m)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finset_sum (fun m _=>(hf j m).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro m _
  unfold f
  rw [intervalIntegral.integral_const_mul,off_fresh_divided_power_convolution S hS j m]

#print axioms off_fresh_signed_clock_rect_eq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

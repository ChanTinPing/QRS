module

public import SATEnergyActualFieldJensen
public import SATEnergyDilutionMeansGuard
public import Response.SATModel.Pulse
@[expose] public section

/-!
# The true selected arm meets the Jensen hypotheses

The physical no-hit factor is strictly positive when the scalar
prior is regular. The two interval-lower moments imply the strict
numerical budgets from the actual Poisson laws. The last estimate
is conditional on the other real arm; the tensor product averaging
comes after this comparison.
-/
noncomputable section
open MeasureTheory Set Response.ER Response.SAT Response.SATModel
namespace Response.SATModel.EnergyBridge

theorem positive_stay_of_regular (ρ : Law)
    (h : ∀ᵐ x ∂ρ.toMeasure,x.val<1) :
    ∀ᵐ a ∂(pushScalar avoid_cont ρ ρ).toMeasure,0<a.val := by
  have hm : (pushScalar avoid_cont ρ ρ).toMeasure =
      (independent ρ ρ).map (Function.uncurry Response.SAT.avoid) := rfl
  rw [hm,ae_map_iff avoid_cont.measurable.aemeasurable
    (measurableSet_lt measurable_const measurable_subtypeVal)]
  unfold independent
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  change 0<1-z.1.val*z.2.val
  exact sub_pos.mpr ((mul_le_of_le_one_right z.1.property.1 z.2.property.2).trans_lt hz)

theorem positive_arm_of_regular (ρ : Law) (d : ℝ)
    (h : ∀ᵐ x ∂ρ.toMeasure,x.val<1) :
    ∀ᵐ a ∂(armPrior d ρ).toMeasure,0<a.val := by
  rw [← Response.SATModel.Field.arm_warning ρ d]
  exact Response.SATModel.Field.arm_pos (positive_stay_of_regular ρ h) d

theorem fieldV_trueArm_Jensen {d D t : ℝ} (hd : (640017/100000:ℝ)≤d)
    (ρ : Law) (h1 : (4291990799/10000000000:ℝ)≤moment ρ 1) (h2 : (2672612650/10000000000:ℝ)≤moment ρ 2)
    (h1' : moment ρ 1<1) (hD : D∈Ioc 0 1) (ht : t∈Icc 0 1) :
    let A := armPrior d ρ
    (∫ a : UnitInterval,a.val*((1-fieldV a.val D)/(1-t*fieldV a.val D))^3 ∂A.toMeasure) ≤
      (308/1000:ℝ)*(∫ a : UnitInterval,
        ((1-warp (6332/10000:ℝ) (fieldV a.val D))/(1-t*warp (6332/10000:ℝ) (fieldV a.val D)))^3 ∂A.toMeasure) := by
  let P := pushScalar avoid_cont ρ ρ
  have hp : 0<moment P 1 := by
    unfold P
    rw [stayMoment_one]
    have hm : 0≤moment ρ 1 := (by norm_num : (0:ℝ)≤4291990799/10000000000).trans h1
    exact sub_pos.mpr (by simpa using pow_lt_pow_left₀ h1' hm (by decide : 2≠0))
  have hp' : moment P 1<1 := by
    unfold P
    rw [stayMoment_one]
    have hm : 0<moment ρ 1 := (by norm_num : (0:ℝ)<4291990799/10000000000).trans_le h1
    exact sub_lt_self _ (sq_pos_of_pos hm)
  have hd₀ : 0≤d := (by norm_num : (0:ℝ)≤640017/100000).trans hd
  have h := fieldV_ARM_Jensen P hd₀ hD ht (by norm_num : (0:ℝ)<6332/10000)
    hp hp' (trueComplement_mean_bound hd ρ h2 hp')
  dsimp only at h
  unfold P at h
  rw [compoundFactor_realArm] at h
  dsimp only
  refine h.trans (mul_le_mul_of_nonneg_right (trueArm_mean_bound hd ρ h1) ?_)
  apply integral_nonneg
  intro a
  have hEq := actualField_read a hD ht.2 (by norm_num : (0:ℝ)<6332/10000)
  change (0:ℝ)≤((1-warp (6332/10000:ℝ) (fieldV a.val D))/(1-t*warp (6332/10000:ℝ) (fieldV a.val D)))^3
  rw [← hEq,inverseCubeRead]
  have hbase : 0<1+((1-t)*((1-D)/D))/(6332/10000:ℝ)*a.val := by
    apply add_pos_of_pos_of_nonneg zero_lt_one
    exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2)
      (div_nonneg (sub_nonneg.mpr hD.2) hD.1.le)) (by norm_num)) a.property.1
  positivity

#print axioms positive_arm_of_regular
#print axioms fieldV_trueArm_Jensen
end Response.SATModel.EnergyBridge

module

public import SATEnergyFullRelayResponse
public import SATEnergyAVRelayRows
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-!
# Expectation of the actual relay row under two independent bare arms

The pointwise stopped-arm coefficient is now identified with the same
row bounded at the selected AV prior. The nonnegative sums are
integrated under the original independent arm law. This does not assert
that current off-path soft statuses are independent or already built.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset MeasureTheory Response.ER Response.SATSign.Schur

theorem schurWitness_unit (n : ℕ) : schurWitness n ∈ Set.Icc 0 1 := by
  rw [northWitness_eq_scaled]
  refine ⟨div_nonneg (Int.cast_nonneg (vInt_pos n).le) (by norm_num),?_⟩
  apply (div_le_one (by norm_num : (0:ℝ)<10000)).mpr
  have hn := (vInt_anti (Nat.zero_le n))
  have h0 : vInt 0 = 10000 := by decide
  rw [h0] at hn
  exact_mod_cast hn

theorem mean_localArmWeight (ν : Law) (a : ℕ) :
    (∫ p : UnitInterval, localArmWeight p.val schurWitness a ∂ν.toMeasure) =
      armRow ν a/10000 := by
  unfold localArmWeight
  have hi (j : ℕ) (_hj : j ∈ range (a+1)) :
      Integrable (fun p : UnitInterval => waitMass p.val j a * schurWitness j) ν.toMeasure :=
    Response.SAT.compact_int ((thinning_continuous a j).mul continuous_const)
  rw [integral_finsetSum _ hi]
  simp_rw [integral_mul_const]
  change (∑ j ∈ range (a+1), thinning ν a j * schurWitness j) = _
  simp_rw [northWitness_eq_scaled,← mul_div_assoc]
  rw [← sum_div,armRow_as_sum]

theorem mean_localRelayRow_given_arm (ν : Law) {A : ℝ} (hA : A ∈ Set.Ioc 0 1) (n : ℕ) :
    (∫ p : UnitInterval, localRelayRow A p.val schurWitness n ∂ν.toMeasure) =
      waitRow A n (armRow ν)/10000 := by
  let f := fun a (p : UnitInterval) => waitMass A n a * localArmWeight p.val schurWitness a
  have hArm (a : ℕ) : Continuous (fun p : UnitInterval => localArmWeight p.val schurWitness a) := by
    unfold localArmWeight
    exact continuous_finsetSum _ (fun j _ => (thinning_continuous a j).mul continuous_const)
  have hf (a : ℕ) : Integrable (f a) ν.toMeasure :=
    Response.SAT.compact_int (continuous_const.mul (hArm a))
  have hb (a : ℕ) (p : UnitInterval) : ‖f a p‖ ≤ waitMass A n a := by
    have hn := waitMass_nonneg hA.1.le hA.2 n a
    have h := localArmWeight_range p.property schurWitness schurWitness_unit a
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn h.1)]
    exact mul_le_of_le_one_right hn (h.2.trans p.property.2)
  have hs : Summable (fun a => ∫ p, ‖f a p‖ ∂ν.toMeasure) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun a => ?_) (waitMass_hasSum hA.1 hA.2 n).summable
    refine (integral_mono (hf a).norm (integrable_const _) (hb a)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  change (∫ p, ∑' a,f a p ∂ν.toMeasure) = _
  rw [← integral_tsum_of_summable_integral_norm hf hs]
  have he (a : ℕ) : (∫ p, f a p ∂ν.toMeasure) =
        (waitMass A n a * armRow ν a)/10000 := by
    unfold f
    rw [integral_const_mul,mean_localArmWeight,mul_div_assoc]
  simp_rw [he,div_eq_mul_inv]
  rw [tsum_mul_right]
  rfl

theorem mean_localRelayRow_two_arms (ν : Law) (hν : ∀ᵐ p ∂ν.toMeasure, 0 < p.val) (n : ℕ) :
    (∫ a : UnitInterval, (∫ d : UnitInterval,
      localRelayRow a.val d.val schurWitness n ∂ν.toMeasure) ∂ν.toMeasure) =
      transverseRow ν n/10000 := by
  have he : (fun a : UnitInterval => ∫ d : UnitInterval,
      localRelayRow a.val d.val schurWitness n ∂ν.toMeasure) =ᵐ[ν.toMeasure]
        fun a : UnitInterval => waitRow a.val n (armRow ν)/10000 := by
    filter_upwards [hν] with a ha
    exact mean_localRelayRow_given_arm ν ⟨ha,a.property.2⟩ n
  rw [integral_congr_ae he,integral_div,transverseRow]

theorem selected_physical_mean_relay_row (n : ℕ) :
    let ν := Response.SAT.armPrior Response.SATModel.Boundary.rate avPrior
    (∫ a : UnitInterval, (∫ d : UnitInterval,
      localRelayRow a.val d.val schurWitness n ∂ν.toMeasure) ∂ν.toMeasure) =
      northCavityRow n := by
  exact mean_localRelayRow_two_arms _ (Response.SATSign.positive_arm
    Response.SATModel.Boundary.regular _) n

#print axioms mean_localArmWeight
#print axioms mean_localRelayRow_two_arms
#print axioms selected_physical_mean_relay_row
end Response.SATModel.EnergyBridge

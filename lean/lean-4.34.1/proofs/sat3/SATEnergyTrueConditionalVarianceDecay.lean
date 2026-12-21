module

public import SATEnergyFixedLeafMass
public import SATEnergyENNSquaredCertificate
@[expose] public section

/-! The actual bare-shape conditional variance is paid by the squared
physical path energy (whose expectation is exactly the Poisson
operator iterate), not a supplied or fitted variance bound. -/
noncomputable section
open scoped Classical ENNReal Topology BigOperators
open MeasureTheory Set Filter Finset Response.ER
namespace Response.SATModel.EnergyBridge
open Response.SATModel

theorem fixedShape_var_le_path (n : ℕ) (s : BareShape n) :
    ENNReal.ofReal (stationaryVar (fixedFrontier n s) (fixedRootScalar n s)) ≤
      (∫⁻ v,trueLeafSlopeMass n (fixedWindow n s v) ∂fixedFrontier n s)*(2:ℝ≥0∞)⁻¹ := by
  let P := Boundary.prior.toMeasure
  let f := fixedRootScalar n s
  have h := physicalVariance_tensor P f (fixedRootScalar_measurable n s) (fixedRootScalar_bound n s)
  have he (i : ShapeLeaves n s) : 0≤physicalEffect P f i := by
    unfold physicalEffect
    exact integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))
  change stationaryVar (fixedFrontier n s) f ≤ (∑ i,physicalEffect P f i)/2 at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => he i),div_eq_mul_inv] at h'
  refine h'.trans ?_
  apply mul_le_mul_of_nonneg_right _ zero_le
  have ha := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => fixedShape_effect_le_slope n s i)
  refine ha.trans_eq ?_
  simp_rw [fixedLeafMass_eq_sum]
  exact (lintegral_finsetSum Finset.univ (fun i _ => fixedLeafSquare_measurable n s i)).symm

theorem true_window_variance_le_leaf (n : ℕ) :
    (∫⁻ w,ENNReal.ofReal ((shapeFiniteMean n (readBareShape n w)-(windowField n w).val)^2)
      ∂(bareWindowLaw n).toMeasure) ≤
    (∫⁻ w,trueLeafSlopeMass n w ∂(bareWindowLaw n).toMeasure)*(2:ℝ≥0∞)⁻¹ := by
  rw [true_shape_conditionalVariance,physical_shape_budget _ (trueLeafSlopeMass_measurable n),
    ← ENNReal.tsum_mul_right]
  refine (_root_.tsum_le_tsum (α := ENNReal)) (fun s => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (fixedShape_var_le_path n s) zero_le

theorem trueENNIter_succ_apply (H : UnitInterval→ℝ≥0∞) (n : ℕ) :
    trueENNIter H (n+1)=ennActualSquaredStep Boundary.prior Boundary.rate (trueENNIter H n) := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    rw [show trueENNIter H (n+2)=trueENNIter (ennActualSquaredStep Boundary.prior Boundary.rate H) (n+1) from rfl,
      ih]
    rfl

theorem trueENNIter_one_le (n : ℕ) (x : UnitInterval) (hx : x.val<1) :
    trueENNIter (fun _ => 1) n x ≤ (996/1000:ℝ≥0∞)^n*ennWitnessWeight x := by
  induction n generalizing x with
  | zero => simpa only [trueENNIter,pow_zero,one_mul] using ennWitnessWeight_ge_one x hx
  | succ n ih =>
    rw [trueENNIter_succ_apply]
    have h := ennActualSquaredStep_mono_good (trueENNIter (fun _ => 1) n)
      (fun z => (996/1000:ℝ≥0∞)^n*ennWitnessWeight z) ih x hx
    rw [ennActualSquaredStep_scaling Boundary.prior Boundary.rate _ ennWitnessWeight_measurable] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (ennActualSquaredStep_witness_bound x hx) zero_le).trans_eq
      (by rw [pow_succ,mul_assoc]))

theorem true_window_leaf_energy_budget (n : ℕ) :
    (∫⁻ w,trueLeafSlopeMass n w ∂(bareWindowLaw n).toMeasure) ≤
      (996/1000:ℝ≥0∞)^n*(5:ℝ≥0∞) := by
  have h := trueLeafSlopeMoment (fun _ => 1) measurable_const n
  simp only [mul_one] at h
  rw [h]
  have hp := Boundary.in_box.2
  have h' : (∫⁻ x,trueENNIter (fun _ => 1) n x ∂Boundary.prior.toMeasure) ≤
      ∫⁻ x,(996/1000:ℝ≥0∞)^n*ennWitnessWeight x ∂Boundary.prior.toMeasure := by
    apply lintegral_mono_ae
    filter_upwards [hp.1.1] with x hx
    exact trueENNIter_one_le n x hx
  refine h'.trans ?_
  rw [lintegral_const_mul _ ennWitnessWeight_measurable]
  have hInv : (∫⁻ x,ennWitnessWeight x ∂Boundary.prior.toMeasure) ≤ 5 := by
    unfold ennWitnessWeight witnessWeight
    rw [← ofReal_integral_eq_lintegral_ofReal hp.1.2 (.of_forall fun x =>
      inv_nonneg.mpr (sub_nonneg.mpr x.property.2))]
    exact (ENNReal.ofReal_le_ofReal hp.2).trans_eq (by norm_num)
  exact mul_le_mul_of_nonneg_left hInv zero_le

theorem true_window_conditionalVariance_decay (n : ℕ) :
    (∫⁻ w,ENNReal.ofReal ((shapeFiniteMean n (readBareShape n w)-(windowField n w).val)^2)
      ∂(bareWindowLaw n).toMeasure) ≤ (996/1000:ℝ≥0∞)^n*5*(2:ℝ≥0∞)⁻¹ :=
  (true_window_variance_le_leaf n).trans
    (mul_le_mul_of_nonneg_right (true_window_leaf_energy_budget n) zero_le)

#print axioms true_window_variance_le_leaf
#print axioms true_window_leaf_energy_budget
#print axioms true_window_conditionalVariance_decay
end Response.SATModel.EnergyBridge

module

public import SATEnergyActualStationaryEndogeny
@[expose] public section

/-! Actual discrete bare-shape reports approximate the true stationary
scalar field, with an explicit L1 bound on the genuine whole half law.
This is a finite-depth countable report, not a finite-alphabet report. -/
set_option maxHeartbeats 750000
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Filter Set Response.ER
namespace Response.SATModel.EnergyBridge
open Response.SATModel

theorem shapeFiniteMean_nonneg (n : ℕ) (s : BareShape n) : 0≤shapeFiniteMean n s := by
  unfold shapeFiniteMean finiteReadMean
  exact div_nonneg (integral_nonneg fun x => (windowField n x).property.1) (by positivity)

def finiteShapeField (n : ℕ) (s : BareShape n) : UnitInterval :=
  ⟨shapeFiniteMean n s,shapeFiniteMean_nonneg n s,le_trans (le_abs_self _) (shapeFiniteMean_bound n s)⟩

theorem finiteShapeField_measurable (n : ℕ) : Measurable (finiteShapeField n) :=
  measurable_of_countable _

def wholeShapeField (n : ℕ) (p : WholeHalf) : UnitInterval :=
  finiteShapeField n (readBareShape n (p n))

theorem wholeShapeField_measurable (n : ℕ) : Measurable (wholeShapeField n) :=
  (finiteShapeField_measurable n).comp ((readBareShape_measurable n).comp (measurable_pi_apply n))

theorem coherentShapeField_L1 (n : ℕ) :
    (∫ p, |(wholeShapeField n p.val).val-coherentRoot p| ∂coherentHalfLaw) ≤
      Real.sqrt ((996/1000:ℝ)^n*(5/2)) := by
  let g := fun p : CoherentHalf => (wholeShapeField n p.val).val-coherentRoot p
  let G := fun p => |g p|
  have hg : Measurable g :=
    ((measurable_subtypeVal.comp (wholeShapeField_measurable n)).comp measurable_subtypeVal).sub
      coherentRoot_measurable
  have gB (p : CoherentHalf) : ‖g p‖≤2 := by
    unfold g
    apply (norm_sub_le ..).trans
    exact (add_le_add (shapeFiniteMean_bound n (readBareShape n (p.val n))) (coherentRoot_bound p)).trans_eq
      (by norm_num)
  have hG : Measurable G := continuous_abs.measurable.comp hg
  have hB (p : CoherentHalf) : ‖G p‖≤2 := by
    simpa [G,Real.norm_eq_abs,abs_abs] using gB p
  have hJ := integral_sq_jensen coherentHalfLaw G hG hB
  have hE (p : CoherentHalf) : G p^2 =
      (finiteReadMean coherentHalfLaw (coherentBareRead n) coherentRoot (coherentBareRead n p)-coherentRoot p)^2 := by
    unfold G
    rw [sq_abs,coherentShapeMean_eq]
    rfl
  simp_rw [hE] at hJ
  exact (Real.le_sqrt (integral_nonneg (fun p => abs_nonneg (g p))) (by positivity)).2
    (hJ.trans (coherent_conditionalVariance_decay n))

theorem true_whole_shapeField_L1 (n : ℕ) :
    (∫ p, |(wholeShapeField n p).val-(p 0).val| ∂wholeBareLaw) ≤
      Real.sqrt ((996/1000:ℝ)^n*(5/2)) := by
  let H := fun p : WholeHalf => |(wholeShapeField n p).val-(p 0).val|
  have hH : Measurable H := continuous_abs.measurable.comp
    ((measurable_subtypeVal.comp (wholeShapeField_measurable n)).sub
      (measurable_subtypeVal.comp (measurable_pi_apply 0)))
  change (∫ p,H p ∂wholeBareLaw)≤_
  rw [← coherentHalfLaw_push,integral_map measurable_subtypeVal.aemeasurable hH.aestronglyMeasurable]
  exact coherentShapeField_L1 n

theorem true_whole_shapeField_tendsto :
    Tendsto (fun n => ∫ p, |(wholeShapeField n p).val-(p 0).val| ∂wholeBareLaw) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤996/1000)
    (by norm_num : (996/1000:ℝ)<1)).mul_const (5/2:ℝ)
  have hz := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simp only [zero_mul,Real.sqrt_zero] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => integral_nonneg (fun _ => abs_nonneg _)) true_whole_shapeField_L1

#print axioms true_whole_shapeField_L1
#print axioms true_whole_shapeField_tendsto
end Response.SATModel.EnergyBridge

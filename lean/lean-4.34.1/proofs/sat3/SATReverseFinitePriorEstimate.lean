module

public import SATReverseOraclePower
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


def priorGap (d : ℕ) (p : WholeHalf) := |(wholeShapeField d p).val-(p 0).val|
def meanGap (d : ℕ) := ∫ p,priorGap d p ∂wholeBareLaw

theorem gap_limit : Tendsto meanGap atTop (𝓝 0) := true_whole_shapeField_tendsto

theorem gap_meas (d : ℕ) : Measurable (priorGap d) :=
  continuous_abs.measurable.comp ((wholeShapeField_measurable d).subtypeVal.sub
    (measurable_pi_apply 0).subtypeVal)

theorem gap_int (d : ℕ) : Integrable (priorGap d) wholeBareLaw := by
  refine Integrable.of_bound (gap_meas d).aestronglyMeasurable 1 (.of_forall fun x=>?_)
  rw [priorGap,Real.norm_eq_abs,abs_abs]
  exact abs_le.mpr ⟨by linarith only [(x 0).property.2,(wholeShapeField d x).property.1],
    by linarith only [(x 0).property.1,(wholeShapeField d x).property.2]⟩

theorem display_abs {A : Type} [MeasurableSpace A]
    (R : Bool→Bool→Measure A) [∀ i j, IsProbabilityMeasure (R i j)]
    (n j : ℕ) (x y : UnitInterval) :
    |display n j x y R| ≤ (n:ℝ)+1 := by
  have h := mul_unitInterval x.property y.property
  rw [display,abs_mul,abs_of_nonneg (pow_nonneg h.1 _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h.1 h.2)).trans (scoreTop_abs R _ _ _)

theorem prior_approx {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure B} [IsProbabilityMeasure μ]
    {x y : B→WholeHalf} (hx : MeasurePreserving x μ wholeBareLaw) (hy : MeasurePreserving y μ wholeBareLaw)
    (R : B→Bool→Bool→Measure A) [∀ t i j, IsProbabilityMeasure (R t i j)]
    {n j d : ℕ} {val : B→ℝ} (hval : Measurable val)
    (he : ∀ᵐ t ∂μ, val t = display n j (x t 0) (y t 0) (R t))
    (hd : Measurable (fun t=>display n j (wholeShapeField d (x t)) (wholeShapeField d (y t)) (R t))) :
    |(∫ t, display n j (wholeShapeField d (x t)) (wholeShapeField d (y t)) (R t) ∂μ) -
      (∫ t,val t ∂μ)| ≤ ((j:ℝ)+2)*(n+1:ℝ)*(meanGap d+meanGap d) := by
  have hv : Integrable val μ := by
    refine Integrable.of_bound hval.aestronglyMeasurable (n+1:ℝ) ?_
    filter_upwards [he] with t ht
    rw [ht,Real.norm_eq_abs]
    exact display_abs _ _ _ _ _
  have hi := Integrable.of_bound (μ:=μ) hd.aestronglyMeasurable (n+1:ℝ)
    (Filter.Eventually.of_forall fun t=>by rw [Real.norm_eq_abs];exact display_abs _ _ _ _ _)
  have h₁ : Integrable (fun t=>priorGap d (x t)) μ := (integrable_map_measure (gap_meas d).aestronglyMeasurable hx.measurable.aemeasurable).mp (hx.map_eq.symm ▸ gap_int d)
  have h₂ : Integrable (fun t=>priorGap d (y t)) μ := (integrable_map_measure (gap_meas d).aestronglyMeasurable hy.measurable.aemeasurable).mp (hy.map_eq.symm ▸ gap_int d)
  have ix : (∫ t,priorGap d (x t) ∂μ) = meanGap d := by
    rw [←integral_map hx.measurable.aemeasurable (gap_meas d).aestronglyMeasurable,hx.map_eq];rfl
  have iy : (∫ t,priorGap d (y t) ∂μ) = meanGap d := by
    rw [←integral_map hy.measurable.aemeasurable (gap_meas d).aestronglyMeasurable,hy.map_eq];rfl
  rw [←integral_sub hi hv,←Real.norm_eq_abs,show meanGap d+meanGap d = (∫ t,priorGap d (x t) ∂μ) + (∫ t,priorGap d (y t) ∂μ) by rw [ix,iy],←integral_add h₁ h₂,←integral_const_mul]
  refine norm_integral_le_of_norm_le ((h₁.add h₂).const_mul _) ?_
  filter_upwards [he] with t ht
  rw [ht,Real.norm_eq_abs]
  exact display_gap (R t) _ _ _ _ _ _

#print axioms prior_approx
end Response.SATModel.ReverseReport.Cavity

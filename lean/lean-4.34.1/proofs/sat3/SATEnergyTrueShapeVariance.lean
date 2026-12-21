module

public import SATEnergyPhysicalShapeConditional
public import SATEnergyLabelledEfronStein
@[expose] public section

/-! Discrete conditional variance along the genuine bare shape
filtration decomposes into the normalizations from the exact physical
fibres. Impossible shapes have weight zero. -/
noncomputable section
open scoped Classical ENNReal Function BigOperators
open MeasureTheory Set Response.ER
namespace Response.SATModel.EnergyBridge

def fixedRootScalar (n : ℕ) (s : BareShape n) (x : ShapeLeaves n s→UnitInterval) : ℝ :=
  (windowField n (fixedWindow n s x)).val

theorem fixedRootScalar_measurable (n : ℕ) (s : BareShape n) :
    Measurable (fixedRootScalar n s) :=
  measurable_subtypeVal.comp ((windowField_meas n).comp (fixedWindow_measurable n s))

theorem fixedRootScalar_bound (n : ℕ) (s : BareShape n) (x : ShapeLeaves n s→UnitInterval) :
    ‖fixedRootScalar n s x‖≤1 := by
  let a := windowField n (fixedWindow n s x)
  change ‖a.val‖≤1
  rw [Real.norm_of_nonneg a.property.1]
  exact a.property.2

def shapeFiniteMean (n : ℕ) (s : BareShape n) : ℝ :=
  finiteReadMean (bareWindowLaw n).toMeasure (readBareShape n) (fun w => (windowField n w).val) s

theorem fixedShapeMean_eq (n : ℕ) (s : BareShape n) (hs : actualShapeMass n s≠0) :
    shapeFiniteMean n s = ∫ x,fixedRootScalar n s x ∂fixedFrontier n s := by
  have hW : Measurable (fun w : FieldWindow n => (windowField n w).val) :=
    measurable_subtypeVal.comp (windowField_meas n)
  unfold shapeFiniteMean finiteReadMean
  change (∫ w,(windowField n w).val ∂(bareWindowLaw n).toMeasure.restrict (reportFibre (readBareShape n) s))/
    (actualShapeMass n s).toReal=_
  rw [physical_bare_shape_restriction,integral_smul_measure,smul_eq_mul]
  have hS : (actualShapeMass n s).toReal≠0 :=
    (ENNReal.toReal_pos hs (actualShapeMass_ne_top n s)).ne'
  rw [mul_comm,mul_div_cancel_right₀ _ hS]
  exact integral_map (fixedWindow_measurable n s).aemeasurable hW.aestronglyMeasurable

theorem physical_shape_budget {n : ℕ} (G : FieldWindow n→ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ w,G w ∂(bareWindowLaw n).toMeasure) =
      ∑' s : BareShape n, actualShapeMass n s*(∫⁻ x,G (fixedWindow n s x) ∂fixedFrontier n s) := by
  let S := fun s : BareShape n => reportFibre (readBareShape n) s
  have hM (s : BareShape n) : MeasurableSet (S s) :=
    reportFibre_measurable (readBareShape_measurable n) s
  have hD : Pairwise (Disjoint on S) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun x ha hb => hij ?_)
    change readBareShape n x=i at ha
    change readBareShape n x=j at hb
    exact ha.symm.trans hb
  have hU : (⋃ s,S s)=Set.univ := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨readBareShape n w,rfl⟩
  have h := lintegral_iUnion (μ:=(bareWindowLaw n).toMeasure) hM hD G
  rw [hU,Measure.restrict_univ] at h
  rw [h]
  congr 1
  funext s
  change (∫⁻ w,G w ∂(bareWindowLaw n).toMeasure.restrict (reportFibre (readBareShape n) s))=_
  rw [physical_bare_shape_restriction,lintegral_smul_measure]
  unfold fixedShapeConditional
  rw [lintegral_map hG (fixedWindow_measurable n s)]
  rfl

theorem true_shape_conditionalVariance {n : ℕ} :
    (∫⁻ w,ENNReal.ofReal ((shapeFiniteMean n (readBareShape n w)-(windowField n w).val)^2)
      ∂(bareWindowLaw n).toMeasure) =
    ∑' s : BareShape n, actualShapeMass n s *
      ENNReal.ofReal (stationaryVar (fixedFrontier n s) (fixedRootScalar n s)) := by
  let G := fun w : FieldWindow n =>
    ENNReal.ofReal ((shapeFiniteMean n (readBareShape n w)-(windowField n w).val)^2)
  have hM : Measurable (shapeFiniteMean n) := measurable_of_countable _
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    (((hM.comp (readBareShape_measurable n)).sub
      (measurable_subtypeVal.comp (windowField_meas n))).pow_const _)
  change (∫⁻ w,G w ∂(bareWindowLaw n).toMeasure)=_
  rw [physical_shape_budget G hG]
  congr 1
  funext s
  by_cases hs : actualShapeMass n s=0
  · simp [hs]
  have hE (x : ShapeLeaves n s→UnitInterval) :
      G (fixedWindow n s x) =
        ENNReal.ofReal (((∫ y,fixedRootScalar n s y ∂fixedFrontier n s)-fixedRootScalar n s x)^2) := by
    unfold G
    rw [fixedWindow_shape n s x,fixedShapeMean_eq n s hs]
    rfl
  simp_rw [hE]
  congr 1
  let f := fixedRootScalar n s
  let μ := fixedFrontier n s
  have hm := fixedRootScalar_measurable n s
  have hb := fixedRootScalar_bound n s
  have hg : Integrable (fun x => (f x-(∫ y,f y ∂μ))^2) μ := by
    have hBound := uniformBound_integral μ f hm hb
    refine uniformBound_integrable μ _ ((hm.sub measurable_const).pow_const _) (K:=(1+1)^2) ?_
    intro x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (hb x) hBound)) _
  have he (x : ShapeLeaves n s→UnitInterval) :
      ((∫ y,f y ∂μ)-f x)^2=(f x-(∫ y,f y ∂μ))^2 := by ring
  change (∫⁻ x,ENNReal.ofReal (((∫ y,f y ∂μ)-f x)^2) ∂μ)=_
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hg (.of_forall fun _ => sq_nonneg _),
    scalar_variance_integral μ f hm hb]
  rfl

#print axioms fixedShapeMean_eq
#print axioms physical_shape_budget
#print axioms true_shape_conditionalVariance
end Response.SATModel.EnergyBridge

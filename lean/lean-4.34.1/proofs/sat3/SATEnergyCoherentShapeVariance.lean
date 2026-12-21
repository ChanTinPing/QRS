module

public import SATEnergyTrueShapeVariance
public import SATEnergyShapeEndogenyCriterion
@[expose] public section

/-! Pass the literal finite variance calculations to the whole coherent
stationary sequence on which the discrete Lévy filtration lives. -/
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical ENNReal BigOperators Topology
open MeasureTheory Set Filter Function Response.ER
namespace Response.SATModel.EnergyBridge
open Response.SATModel

def coherentHalfLaw : Measure CoherentHalf :=
  wholeBareLaw.comap (Subtype.val : CoherentHalf→WholeHalf)

theorem coherentHalfLaw_push : Measure.map (Subtype.val : CoherentHalf→WholeHalf) coherentHalfLaw = wholeBareLaw := by
  exact (map_comap_subtypeVal windowCoherent_measurable wholeBareLaw).trans
    (Measure.restrict_eq_self_of_ae_mem wholeBareLaw_coherent)

instance coherentHalfLaw_probability : IsProbabilityMeasure coherentHalfLaw := by
  constructor
  have h := congrArg (fun μ : Measure WholeHalf => μ Set.univ) coherentHalfLaw_push
  rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
    Set.preimage_univ,show wholeBareLaw Set.univ=1 from measure_univ] at h
  exact h

def coherentDepthRead (n : ℕ) (p : CoherentHalf) : FieldWindow n := p.val n

theorem coherentDepthRead_measurable (n : ℕ) : Measurable (coherentDepthRead n) :=
  (measurable_pi_apply n).comp measurable_subtypeVal

theorem coherentDepthRead_push (n : ℕ) :
    Measure.map (coherentDepthRead n) coherentHalfLaw = (bareWindowLaw n).toMeasure := by
  change Measure.map (Function.eval n ∘ (Subtype.val : CoherentHalf→WholeHalf)) coherentHalfLaw=_
  rw [← Measure.map_map (measurable_pi_apply n) measurable_subtypeVal,coherentHalfLaw_push,wholeBareLaw_window]
  rfl

def coherentRoot (p : CoherentHalf) : ℝ := (p.val 0).val

theorem coherentRoot_measurable : Measurable coherentRoot :=
  measurable_subtypeVal.comp (coherentDepthRead_measurable 0)

theorem coherentRoot_at_level (n : ℕ) (p : CoherentHalf) :
    coherentRoot p=(windowField n (coherentDepthRead n p)).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih]
    change (windowField n (p.val n)).val=_
    rw [p.property n,coarseWindow_preserves_field]
    rfl

theorem coherentRoot_bound (p : CoherentHalf) : ‖coherentRoot p‖≤1 := by
  unfold coherentRoot
  rw [Real.norm_of_nonneg (p.val 0).property.1]
  exact (p.val 0).property.2

theorem coherentShapeMean_eq (n : ℕ) (s : BareShape n) :
    finiteReadMean coherentHalfLaw (coherentBareRead n) coherentRoot s=shapeFiniteMean n s := by
  let M := (bareWindowLaw n).toMeasure
  let f := coherentDepthRead n
  let S := reportFibre (readBareShape n) s
  have hF := coherentDepthRead_measurable n
  have hS := reportFibre_measurable (readBareShape_measurable n) s
  have hQ : Measure.map f (coherentHalfLaw.restrict (f ⁻¹' S))=M.restrict S := by
    rw [← Measure.restrict_map hF hS,coherentDepthRead_push]
  have ha : coherentHalfLaw (f ⁻¹' S)=M S := by
    exact (Measure.map_apply hF hS).symm.trans
      (congrArg (fun μ : Measure (FieldWindow n) => μ S) (coherentDepthRead_push n))
  unfold finiteReadMean shapeFiniteMean
  change (∫ p,coherentRoot p ∂coherentHalfLaw.restrict (f ⁻¹' S))/coherentHalfLaw.real (f ⁻¹' S) =
    (∫ p,(windowField n p).val ∂M.restrict S)/M.real S
  have hf : Measurable (fun p : FieldWindow n => (windowField n p).val) :=
    measurable_subtypeVal.comp (windowField_meas n)
  have hI : (∫ p,coherentRoot p ∂coherentHalfLaw.restrict (f ⁻¹' S)) =
      ∫ p,(windowField n p).val ∂M.restrict S := by
    rw [← hQ,integral_map hF.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall (coherentRoot_at_level n))
  rw [hI]
  simp only [Measure.real,ha]

theorem coherentRoot_conditionalVariance_decomp (n : ℕ) :
    (∫⁻ p,ENNReal.ofReal ((finiteReadMean coherentHalfLaw (coherentBareRead n) coherentRoot
        (coherentBareRead n p)-coherentRoot p)^2) ∂coherentHalfLaw) =
      ∫⁻ w,ENNReal.ofReal ((shapeFiniteMean n (readBareShape n w)-(windowField n w).val)^2)
        ∂(bareWindowLaw n).toMeasure := by
  let F := fun w : FieldWindow n =>
    ENNReal.ofReal ((shapeFiniteMean n (readBareShape n w)-(windowField n w).val)^2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((((measurable_of_countable (shapeFiniteMean n)).comp (readBareShape_measurable n)).sub
      (measurable_subtypeVal.comp (windowField_meas n))).pow_const _)
  have he (p : CoherentHalf) : ENNReal.ofReal
      ((finiteReadMean coherentHalfLaw (coherentBareRead n) coherentRoot
        (coherentBareRead n p)-coherentRoot p)^2) = F (coherentDepthRead n p) := by
    rw [coherentShapeMean_eq,coherentRoot_at_level n p]
    rfl
  rw [lintegral_congr he,← lintegral_map hF (coherentDepthRead_measurable n),coherentDepthRead_push]

theorem shapeFiniteMean_bound (n : ℕ) (s : BareShape n) : ‖shapeFiniteMean n s‖≤1 := by
  by_cases hs : actualShapeMass n s=0
  · change ‖(∫ x in reportFibre (readBareShape n) s,(windowField n x).val ∂(bareWindowLaw n).toMeasure) /
      (actualShapeMass n s).toReal‖≤1
    simp [hs]
  · rw [fixedShapeMean_eq n s hs]
    exact uniformBound_integral _ _ (fixedRootScalar_measurable n s) (fixedRootScalar_bound n s)

theorem coherentRoot_conditionalVariance_integrable (n : ℕ) :
    Integrable (fun p => (finiteReadMean coherentHalfLaw (coherentBareRead n) coherentRoot
      (coherentBareRead n p)-coherentRoot p)^2) coherentHalfLaw := by
  let F := fun p : CoherentHalf => (shapeFiniteMean n (coherentBareRead n p)-coherentRoot p)^2
  have hF : Measurable F :=
    (((measurable_of_countable (shapeFiniteMean n)).comp (coherentBareRead_measurable n)).sub
      coherentRoot_measurable).pow_const _
  simp_rw [coherentShapeMean_eq]
  refine uniformBound_integrable coherentHalfLaw F hF (K:=(1+1)^2) (fun p => ?_)
  unfold F
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
    (add_le_add (shapeFiniteMean_bound n _) (coherentRoot_bound p))) _

#print axioms coherentDepthRead_push
#print axioms coherentShapeMean_eq
#print axioms coherentRoot_conditionalVariance_decomp
end Response.SATModel.EnergyBridge

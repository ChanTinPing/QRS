module

public import TrueFourCyclePairedPathShape
public import BookPrivateCavityPaidPairWindow
public import BookJointSurvivalTimedIntegral
@[expose] public section

/-! Exact scalar clock payment for a retained decreasing pivotal chain,
after the completed geometric and private-section comparison. No
factorial is claimed before distinct paid coordinates are selected. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.OffPathEnvelope
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem unit_paid_pair_weight_marginal (D : ℝ) (hD : 0 < D) :
    ∫⁻ t, weightENN D t ∂clockMeasure =
      ENNReal.ofReal (paidWindowMass D 1) := by
  unfold clockMeasure
  have hI : IntegrableOn (weight D) (Ioc (0:ℝ) 1) volume :=
    (weight_continuousOn hD.le).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (weight D t) = _
  rw [← weight_integral_paid_window hD (by simp : (1:ℝ) ∈ Icc 0 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact (ofReal_integral_eq_lintegral_ofReal hI
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun t ht =>
      (weight_pos hD.le ht.1.le).le)).symm

theorem unit_paid_pair_weight_ordered_pay (D : ℝ) (hD : 0 < D) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => clockMeasure.withDensity (weightENN D)))
      {x : Fin m → ℝ | StrictMono x} =
      (ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹ := by
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hm := unit_paid_pair_weight_marginal D hD
  rw [← hm]
  apply density_ordered_simplex
  · rw [hm]
    have hPos : 0 < paidWindowMass D 1 := by
      unfold paidWindowMass
      apply div_pos (Real.log_pos (by nlinarith)) (by positivity)
    exact (ENNReal.ofReal_pos.mpr hPos).ne'
  · rw [hm]
    exact ENNReal.ofReal_lt_top

/-- In a pointwise paid-section upper bound, one factor of the
exact logarithmic mass belongs to each distinct retained clock.
The conforming graph/history is not used as a conditioning law. -/
theorem true_cut_paid_chain_mass_upper {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (D : ℝ) (hD : 0 < D) (m : ℕ)
    {F : Set ((Fin m → ℝ) × Y)} (hF : MeasurableSet F)
    (β : ℝ≥0∞)
    (hOrder : ∀ x : Fin m → ℝ, ¬ StrictMono x → Prod.mk x ⁻¹' F = ∅)
    (hFixed : ∀ x : Fin m → ℝ, StrictMono x →
      ν (Prod.mk x ⁻¹' F) ≤ β * ∏ j, weightENN D (x j)) :
    ((Measure.pi (fun _ : Fin m => clockMeasure)).prod ν) F ≤
      β * ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  let μ := Measure.pi (fun _ : Fin m => clockMeasure)
  let J : Set (Fin m → ℝ) := {x | StrictMono x}
  let w (x : Fin m → ℝ) := ∏ j, weightENN D (x j)
  have hJ : MeasurableSet J := by
    classical
    change MeasurableSet {x : Fin m → ℝ | StrictMono x}
    simp only [StrictMono,ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    apply MeasurableSet.iInter
    intro b
    by_cases h : a < b
    · simpa [h] using measurableSet_lt
        (measurable_pi_apply a : Measurable (fun x : Fin m → ℝ => x a)) (measurable_pi_apply b)
    · simp [h]
  have hw : Measurable w := Finset.measurable_prod _ (fun i _ =>
    (weightENN_measurable D).comp (measurable_pi_apply i))
  have hM := pinned_sections_weighted_upper μ ν hF hJ w hw β hOrder hFixed
  change (μ.prod ν) F ≤ β * _
  refine hM.trans ?_
  have hDens : μ.withDensity w = Measure.pi (fun _ : Fin m => clockMeasure.withDensity (weightENN D)) := by
    apply pi_fin_withDensity (fun _ => ℝ) (fun _ => clockMeasure) (fun _ => weightENN D)
    · intro i; exact weightENN_measurable D
    · intro i
      rw [unit_paid_pair_weight_marginal D hD]
      exact ENNReal.ofReal_ne_top
  rw [hDens,unit_paid_pair_weight_ordered_pay D hD m]
 
end
end JSP960.TrueFourCycle


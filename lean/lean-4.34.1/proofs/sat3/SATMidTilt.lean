module

public import Response.SAT.Optimize
public import Response.SAT.Improved
@[expose] public section

/-! A size-biased observation with two possibly different arm laws. -/

open MeasureTheory
noncomputable section
namespace Response.SATSign.Middle
open ER (Law UnitInterval)
open SAT

variable {ρ σ : Law} {A B : ChannelLaw}

def tiltedPair (A B : ChannelLaw) : Measure Input :=
  (byWeight (coupled A B) like).map send

theorem positive_pair (hρ : safe ρ) (σ : Law) :
    ∀ᵐ p ∂independent ρ σ, 0 < applyVal alive p :=
  (show ∀ᵐ p ∂independent ρ σ, 0 < p.1.val from
    Measure.quasiMeasurePreserving_fst.ae hρ.1).mono fun p hp =>
    W_pos hp p.2.property.1 p.2.property.2

variable (ha : Calibrated ρ A) (hb : Calibrated σ B) (hρ : safe ρ)

theorem normal_pair (ha : Calibrated ρ A) (hb : Calibrated σ B) (hρ : safe ρ) :
    IsProbabilityMeasure (tiltedPair A B) := by
  have he : (∫ p, like p ∂coupled A B) = 1 := by
    simpa using likelihood ha hb (positive_pair hρ σ)
      (measurable_const (a := (1:ℝ)))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall like_nn)
    like_meas.aestronglyMeasurable] at he
  constructor
  rw [tiltedPair,Measure.map_apply send_meas MeasurableSet.univ,Set.preimage_univ,
    byWeight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hn : (∫⁻ p, ENNReal.ofReal (like p) ∂coupled A B) ≠ ⊤ := by
    intro ht
    rw [ht,ENNReal.toReal_top] at he
    norm_num at he
  exact (ENNReal.ofReal_toReal hn).symm.trans ((congrArg ENNReal.ofReal he).trans ENNReal.ofReal_one)


def output (ha : Calibrated ρ A) (hb : Calibrated σ B) (hρ : safe ρ) : ChannelLaw :=
  ⟨tiltedPair A B,normal_pair ha hb hρ⟩

theorem output_mean {g : Input → ℝ} (hg : Measurable g) :
    (∫ p, g p ∂(output ha hb hρ).toMeasure) = ∫ p, like p * g (send p) ∂coupled A B := by
  change (∫ p, g p ∂tiltedPair A B) = _
  rw [tiltedPair,integral_map_of_stronglyMeasurable send_meas hg.stronglyMeasurable,
    weighted _ like_meas like_nn]

def base (ρ σ : Law) : Law :=
  ⟨(independent ρ σ).map (Function.uncurry report),
    by
    constructor
    rw [Measure.map_apply report_meas MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem output_cal : Calibrated (base ρ σ) (output ha hb hρ) := by
  intro g hg
  have he : (base ρ σ).toMeasure =
      (independent ρ σ).map (Function.uncurry report) := rfl
  have ha' : Measurable (fun p : Input => g p.1) := by fun_prop
  have hb' : Measurable (fun p : Input => p.2.val*g p.1) := by fun_prop
  have hc : Measurable (fun x : UnitInterval => x.val*g x) := by fun_prop
  rw [he,output_mean ha hb hρ ha',output_mean ha hb hρ hb',
    integral_map_of_stronglyMeasurable report_meas hg.stronglyMeasurable,
    integral_map_of_stronglyMeasurable report_meas hc.stronglyMeasurable]
  exact ⟨likelihood ha hb (positive_pair hρ σ) (hg.measurable.comp report_meas),
    likelihood_force ha hb (hg.measurable.comp report_meas)⟩

theorem base_regular (hρ : safe ρ) (σ : Law) : Regular (base ρ σ) := by
  have he : (base ρ σ).toMeasure =
      (independent ρ σ).map (Function.uncurry report) := rfl
  have hpos : ∀ᵐ p ∂independent ρ σ, 0 < p.1.val :=
    Measure.quasiMeasurePreserving_fst.ae hρ.1
  rw [Regular,he]
  constructor
  · apply (ae_map_iff report_meas.aemeasurable
      (measurableSet_lt measurable_subtypeVal measurable_const)).mpr
    filter_upwards [hpos] with p hp
    exact report_lt ((p.1,p.1),(p.2,p.2)) hp
  have hg : Measurable (fun x : UnitInterval => (1-x.val)⁻¹) := by fun_prop
  apply (integrable_map_measure hg.aestronglyMeasurable report_meas.aemeasurable).mpr
  apply (hρ.2.comp_fst σ.toMeasure).mono' (hg.comp report_meas).aestronglyMeasurable
  filter_upwards [hpos] with p hp
  change ‖(1-update p.1.val p.2.val)⁻¹‖ ≤ p.1.val⁻¹
  have hw := W_pos hp p.2.property.1 p.2.property.2
  have hx : 1-update p.1.val p.2.val = p.1.val / W p.1.val p.2.val := by
    unfold update
    field_simp
    linarith [balance p.1.val p.2.val]
  rw [hx,Real.norm_of_nonneg (inv_nonneg.mpr (div_nonneg hp.le hw.le)),inv_div]
  exact (div_le_div_of_nonneg_right (alive p.1 p.2).property.2 hp.le).trans_eq (one_div _)

end Response.SATSign.Middle

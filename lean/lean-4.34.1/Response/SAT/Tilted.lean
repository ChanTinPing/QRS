module

public import Response.SAT.Like
@[expose] public section
open MeasureTheory Real
open scoped Classical
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval)

def send (p : Input × Input) : Input :=
  (Function.uncurry report (before p),Function.uncurry report (after p))

theorem send_meas : Measurable send :=
  (report_meas.comp (show Measurable before by unfold before; fun_prop)).prodMk
    (report_meas.comp (show Measurable after by unfold after; fun_prop))

def tilted (d : ℝ) (μ : ChannelLaw) : Measure Input :=
  (byWeight (stars d μ) like).map send

def transform (d : ℝ) (μ : ChannelLaw) : ChannelLaw :=
  if h : IsProbabilityMeasure (tilted d μ) then (⟨tilted d μ,h⟩ : ChannelLaw) else μ

def positiveStar (d : ℝ) (ρ : Law) :=
  ∀ᵐ p ∂independent (armPrior d ρ) (armPrior d ρ), 0 < applyVal alive p

variable {ρ : Law} {μ : ChannelLaw} {d : ℝ}

theorem normalized (h : Calibrated ρ μ) (hp : positiveStar d ρ) :
    IsProbabilityMeasure (tilted d μ) := by
  have he : (∫ p, like p ∂stars d μ) = 1 := by
    simpa [stars] using likelihood (h.arm d) (h.arm d) hp
      (measurable_const (a := (1:ℝ)))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall like_nn)
    like_meas.aestronglyMeasurable] at he
  constructor
  rw [tilted,Measure.map_apply send_meas MeasurableSet.univ,Set.preimage_univ,
    byWeight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hn : (∫⁻ p, ENNReal.ofReal (like p) ∂stars d μ) ≠ ⊤ := by
    intro ht
    rw [ht,ENNReal.toReal_top] at he
    norm_num at he
  exact (ENNReal.ofReal_toReal hn).symm.trans ((congrArg ENNReal.ofReal he).trans ENNReal.ofReal_one)

theorem transform_mean (h : Calibrated ρ μ) (hp : positiveStar d ρ)
    {g : Input → ℝ} (hg : Measurable g) :
    (∫ p, g p ∂(transform d μ).toMeasure) = ∫ p, like p * g (send p) ∂stars d μ := by
  have h0 : (transform d μ).toMeasure = tilted d μ := by
    have e : transform d μ = (⟨tilted d μ,normalized h hp⟩ : ChannelLaw) := by
      unfold transform
      exact dite_eq_left (normalized h hp)
    exact congrArg (fun p : ChannelLaw => p.toMeasure) e
  rw [h0,tilted,integral_map_of_stronglyMeasurable send_meas hg.stronglyMeasurable,
    weighted _ like_meas like_nn]
theorem output_calibrated (h : Calibrated ρ μ) (hp : positiveStar d ρ) :
    Calibrated (scalar d ρ) (transform d μ) := by
  intro g hg
  have he : (scalar d ρ).toMeasure =
      (independent (armPrior d ρ) (armPrior d ρ)).map (Function.uncurry report) := rfl
  have ha : Measurable (fun p : Input => g p.1) := by fun_prop
  have hb : Measurable (fun p : Input => p.2.val*g p.1) := by fun_prop
  have hc : Measurable (fun x : UnitInterval => x.val*g x) := by fun_prop
  rw [he,transform_mean h hp ha, transform_mean h hp hb,
    integral_map_of_stronglyMeasurable report_meas hg.stronglyMeasurable,
    integral_map_of_stronglyMeasurable report_meas hc.stronglyMeasurable]
  exact ⟨likelihood (h.arm d) (h.arm d) hp (hg.measurable.comp report_meas),
    likelihood_force (h.arm d) (h.arm d) (hg.measurable.comp report_meas)⟩
end Response.SAT
#print axioms Response.SAT.output_calibrated

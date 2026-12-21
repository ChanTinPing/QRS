module

public import SATReverseReportValue
public import Mathlib.MeasureTheory.Integral.Layercake
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {Q : Type} [MeasurableSpace Q]

theorem event_profile_int (μ : Measure Q) [IsProbabilityMeasure μ] (c : ℝ) (f : Q → ℝ) :
    Integrable (fun t=>μ.real {q| t ≤ f q}) (volume.restrict (Ioc 0 c)) := by
  have ha : Antitone (fun t=>μ {q| t ≤ f q}) :=
    fun _ _ hab=>measure_mono fun _ h=>hab.trans h
  exact Integrable.of_bound ha.measurable.ennreal_toReal.aestronglyMeasurable 1
    (.of_forall fun t=>by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg];exact measureReal_le_one)

theorem decision_transport (μ ν : Measure Q) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0≤c) {f : Q → ℝ} (hf : Measurable f) (h : ∀ x,|f x|≤c) :
    |(∫ q,f q ∂μ)-(∫ q,f q ∂ν)| ≤ 2*c*jointEventTV μ ν := by
  let g := fun q=>f q+c
  have hg : Measurable g := hf.add measurable_const
  have he (M : Measure Q) [IsProbabilityMeasure M] :
      (∫ q,f q ∂M)+c = ∫ t in Ioc 0 (2*c),M.real {q|t≤g q} := by
    have hi : Integrable f M := Integrable.of_bound hf.aestronglyMeasurable c
      (.of_forall fun q=>by simpa only [Real.norm_eq_abs] using h q)
    have hi' : Integrable g M := hi.add (integrable_const _)
    rw [←hi'.integral_eq_integral_Ioc_meas_le
      (.of_forall fun q=>by change 0≤f q+c; linarith only [(abs_le.mp (h q)).1])
      (.of_forall fun q=>by change f q+c ≤ 2*c; linarith only [(abs_le.mp (h q)).2])]
    simp only [g, integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [←add_sub_add_right_eq_sub _ _ c,he μ,he ν,
    ← integral_sub (event_profile_int μ _ g) (event_profile_int ν _ g)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _=>abs_nonneg _) (integrable_const (jointEventTV μ ν))
    (.of_forall fun t=>abs_event_le_jointEventTV μ ν
      (measurableSet_le (measurable_const (a:=t)) hg))).trans_eq ?_)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by positivity),sub_zero,smul_eq_mul]

#print axioms decision_transport
end Response.SATModel.ReverseReport.Cavity

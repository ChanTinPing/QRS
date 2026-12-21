module

public import MetastateSpec
@[expose] public section

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap TopologicalSpace
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

instance polishState : PolishSpace State :=
  (continuous_code.isClosedEmbedding code_injective).polishSpace

private theorem codeMeas : Measurable code := by
  apply Measurable.of_eval
  intro w
  have h (p : State) := (continuous_word w).integrable_of_hasCompactSupport
    (μ := (p : Measure Config)) (.of_compactSpace _)
  simp only [code, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (h _)]
  exact ((Measure.measurable_lintegral (continuous_word w).measurable.ennreal_ofReal).comp
    measurable_subtypeVal).ennreal_toReal.sub
    (((Measure.measurable_lintegral (continuous_word w).measurable.neg.ennreal_ofReal).comp
      measurable_subtypeVal).ennreal_toReal)

private theorem coeMeas :
    @Measurable State (Measure Config) (borel State) _ ProbabilityMeasure.toMeasure := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro A hA
  obtain ⟨F,U,_,rfl⟩ := (mem_measurableCylinders _).mp hA
  have h : IsClopen (cylinder F U : Set Config) :=
    (isClopen_discrete U).preimage F.continuous_restrict
  have hc : Continuous (fun p : State => (p : Measure Config) (cylinder F U)) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_id : Tendsto id (𝓝 p) (𝓝 p)) (by simp [h.frontier_eq])
  exact hc.borel_measurable

instance borelState : BorelSpace State := by
  refine ⟨le_antisymm (measurable_iff_comap_le.mp coeMeas) ?_⟩
  have hm := measurable_iff_comap_le.mp codeMeas
  have he := (continuous_code.isClosedEmbedding code_injective).isEmbedding.eq_induced
  rw [he, borel_comap, ← BorelSpace.measurable_eq]
  exact hm

theorem measurable_plus (β σ : ℝ) (j : Selection) (n : ℕ) :
    Measurable (plus β σ j n) := by
  apply (continuous_code.isClosedEmbedding code_injective).measurableEmbedding.measurable_comp_iff.mp
  refine Measurable.of_eval fun w => ?_
  simp only [Function.comp_apply,code_plus]
  exact FVChaos.measurable_mean _ _ _ _ _

theorem continuous_reverse : Continuous reverse := by
  apply (continuous_code.isClosedEmbedding code_injective).isEmbedding.continuous_iff.mpr
  refine continuous_pi fun w => ?_
  simp only [Function.comp_apply,code_reverse]
  exact continuous_const.mul ((continuous_apply w).comp continuous_code)

theorem measurable_asym : MeasurableSet Asym :=
  (measurableSet_eq_fun continuous_reverse.measurable measurable_id).compl

def joint (ν : Measure ℝ) [IsProbabilityMeasure ν] (β σ : ℝ) (j : Selection) (n : ℕ) :
    ProbabilityMeasure (Ω × State) :=
  ⟨(μ ν).map (fun ω => (ω, plus β σ j n ω)),
    inferInstance⟩

theorem coe_joint (ν : Measure ℝ) [IsProbabilityMeasure ν] (β σ : ℝ) (j : Selection) (n : ℕ) :
    (joint ν β σ j n : Measure (Ω × State)) =
      (μ ν).map (fun ω => (ω, plus β σ j n ω)) := rfl

end
end FVGibbs.Metastate

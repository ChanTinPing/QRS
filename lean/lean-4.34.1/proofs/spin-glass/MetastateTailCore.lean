module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-!
# Passing an open-event bound through continuous conditional sampling

If the conditional law depends continuously on the point being sampled,
the probability of an open event under that law can be approximated from
below by continuous tests. This transfers upper bounds without changing
the event or the constants.
-/

namespace FVGibbs.Metastate
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
private theorem approx_open [TopologicalSpace.MetrizableSpace X]
    (A : Y → ProbabilityMeasure X) (hA : Continuous A) {E : Set X} (hE : IsOpen E) :
    ∃ f : ℕ → Y →ᵇ ℝ, (∀ n y, 0 ≤ f n y ∧ f n y ≤ (A y : Measure X).real E) ∧
      ∀ y, Tendsto (fun n => f n y) atTop (𝓝 ((A y : Measure X).real E)) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let δ : ℕ → ℝ := fun n => 1/(n+1)
  have hp (n) : 0 < δ n := by unfold δ; positivity
  let g : ℕ → X → ℝ := fun n x => thickenedIndicator (hp n) Eᶜ x
  have hg (n x) : g n x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨NNReal.coe_nonneg _, thickenedIndicator_le_one (hp n) Eᶜ x⟩
  let G : ℕ → X →ᵇ ℝ := fun n => .mkOfBound
    ⟨g n, NNReal.continuous_coe.comp (thickenedIndicator (hp n) Eᶜ).continuous⟩ 1 (fun x y => by
      rw [Real.dist_eq, abs_le]
      change -1 ≤ g n x - g n y ∧ g n x - g n y ≤ 1
      constructor <;> linarith [(hg n x).1,(hg n x).2,(hg n y).1,(hg n y).2])
  let F (n : ℕ) (y : Y) := 1 - ∫ x, g n x ∂(A y : Measure X)
  have hf (n) : Continuous (F n) :=
    continuous_const.sub ((ProbabilityMeasure.continuous_integral
      (G n)).comp hA)
  have hb (n y) : 0 ≤ F n y ∧ F n y ≤ (A y : Measure X).real E := by
    have hi : Integrable (g n) (A y : Measure X) := integrable_thickenedIndicator _ _
    have hl : (A y : Measure X).real Eᶜ ≤ ∫ x, g n x ∂(A y : Measure X) := by
      rw [← integral_indicator_one hE.measurableSet.compl]
      refine integral_mono ((integrable_const _).indicator hE.measurableSet.compl) hi ?_
      have h := indicator_le_thickenedIndicator (hp n) Eᶜ
      intro x
      by_cases hx : x ∈ Eᶜ
      · rw [Set.indicator_of_mem hx]
        have hh := h x
        rw [Set.indicator_of_mem hx] at hh
        exact hh
      rw [Set.indicator_of_notMem hx]
      exact (hg n x).1
    have hu := integral_mono hi (integrable_const (1:ℝ)) (fun x => (hg n x).2)
    rw [measureReal_compl hE.measurableSet, probReal_univ] at hl
    simp only [integral_const, probReal_univ, one_smul] at hu
    exact ⟨sub_nonneg.mpr hu, by unfold F; linarith only [hl]⟩
  have h1 (n y) : F n y ≤ 1 := (hb n y).2.trans measureReal_le_one
  refine ⟨fun n => .mkOfBound ⟨F n,hf n⟩ 1 (fun x y => ?_), hb, ?_⟩
  · rw [Real.dist_eq, abs_le]
    change -1 ≤ F n x - F n y ∧ F n x - F n y ≤ 1
    constructor <;> linarith [(hb n x).1,h1 n x,(hb n y).1,h1 n y]
  intro y
  have ht := tendsto_integral_thickenedIndicator_of_isClosed (A y : Measure X)
    hE.isClosed_compl hp tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [measureReal_compl hE.measurableSet, probReal_univ, sub_sub_cancel] at hs
  exact hs

theorem measurable_sample_open [TopologicalSpace.MetrizableSpace X]
    (A : Y → ProbabilityMeasure X) (hA : Continuous A) {E : Set X} (hE : IsOpen E) :
    Measurable (fun y => (A y : Measure X).real E) := by
  obtain ⟨f,_,hlim⟩ := approx_open A hA hE
  exact measurable_of_tendsto_metrizable (fun n => (f n).continuous.measurable)
    (tendsto_pi_nhds.mpr hlim)

theorem open_bound [TopologicalSpace.MetrizableSpace X]
    (A : Y → ProbabilityMeasure X) (hA : Continuous A) {E : Set X} (hE : IsOpen E)
    {ρs : ℕ → ProbabilityMeasure Y} {ρ : ProbabilityMeasure Y}
    (ht : Tendsto ρs atTop (𝓝 ρ)) {C : ℝ}
    (hb : ∀ᶠ n in atTop, (∫ y, (A y : Measure X).real E ∂(ρs n : Measure Y)) ≤ C) :
    (∫ y, (A y : Measure X).real E ∂(ρ : Measure Y)) ≤ C := by
  obtain ⟨f,hf,hlim⟩ := approx_open A hA hE
  have hm := measurable_of_tendsto_metrizable (fun n => (f n).continuous.measurable)
    (tendsto_pi_nhds.mpr hlim)
  have h1 (n y) : ‖f n y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf n y).1]
    exact (hf n y).2.trans measureReal_le_one
  have ht' := tendsto_integral_of_dominated_convergence (μ := (ρ : Measure Y))
    (F := fun n => ⇑(f n)) (fun _ => (1:ℝ)) (fun n => (f n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (h1 n)) (ae_of_all _ hlim)
  refine le_of_tendsto ht' (Eventually.of_forall fun k => ?_)
  refine le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (f k)) ?_
  filter_upwards [hb] with n hn
  refine le_trans (integral_mono (.of_bound (f k).continuous.aestronglyMeasurable 1
    (ae_of_all _ (h1 k))) (.of_bound hm.aestronglyMeasurable 1 ?_) (fun y => (hf k y).2)) hn
  exact ae_of_all _ (fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one)

end
end FVGibbs.Metastate

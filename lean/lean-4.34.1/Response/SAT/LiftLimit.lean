module

public import Response.Observation.Delta
@[expose] public section
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Response.SAT.Green
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {F : X → ℝ} {c : ℝ}

theorem limit (hi : ∀ n, Integrable (f n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hm : ∀ᵐ x ∂μ, Monotone fun n => f n x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hc : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 c)) :
    Integrable F μ ∧ (∫ x, F x ∂μ) = c := by
  have he := lintegral_tendsto_of_tendsto_of_monotone
    (f := fun n x => ENNReal.ofReal (f n x)) (F := fun x => ENNReal.ofReal (F x))
    (fun n => (hi n).aemeasurable.ennreal_ofReal)
    (hm.mono fun _ h _ _ hle => ENNReal.ofReal_le_ofReal (h hle))
    (ht.mono fun _ h => ENNReal.tendsto_ofReal h)
  have he' : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) = ENNReal.ofReal c := by
    refine tendsto_nhds_unique he ((ENNReal.tendsto_ofReal hc).congr ?_)
    exact fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)
  have hnn : 0 ≤ᵐ[μ] F := by
    filter_upwards [ht,ae_all_iff.mpr hn] with x hx h
    exact ge_of_tendsto' hx h
  have hF : Integrable F μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) ht,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn,he']
    exact ENNReal.ofReal_lt_top
  exact ⟨hF,tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hi hF hm ht) hc⟩
end Response.SAT.Green

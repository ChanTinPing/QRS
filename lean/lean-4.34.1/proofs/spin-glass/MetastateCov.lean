module

public import MetastateCovKernel
public import MetastateConst
@[expose] public section

/-!
# The asymmetric mass of the conditional distribution

The covariance identity is an identity of measures. Applying it to
the measurable set of noninvariant states makes the conditional mass
unchanged by any finite independent resampling, almost surely.
-/

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal ProbabilityTheory
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {β σ : ℝ} {j : Selection} {T : Finset Key → Ω → Ω → State → State}
    {u : ℕ → ℕ} {ρ : ProbabilityMeasure (Ω × State)}

theorem covariance_mass (hρ : (ρ : Measure (Ω × State)).fst = μ ν)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ))
    (ha : Act β σ j T)
    (hmass : (1:ℝ≥0∞)/2 ≤ (ρ : Measure (Ω × State)) {z | z.2 ∈ Asym}) :
    let κ := (ρ : Measure (Ω × State)).condKernel
    (∀ F, ∀ᵐ z ∂(μ ν).prod (μ ν), κ (resample F z.1 z.2) = (κ z.1).map (T F z.1 z.2)) ∧
      ∃ a : ℝ≥0∞, (1:ℝ≥0∞)/2 ≤ a ∧ ∀ᵐ ω ∂μ ν, κ ω Asym = a := by
  let κ := (ρ : Measure (Ω × State)).condKernel
  have h := covariance hρ hu ht ha
  have hi (F : Finset Key) : ∀ᵐ z ∂(μ ν).prod (μ ν),
      κ (resample F z.1 z.2) Asym = κ z.1 Asym := by
    filter_upwards [h F] with z hz
    have he : T F z.1 z.2 ⁻¹' Asym = Asym := Set.ext (ha.asym F z.1 z.2)
    change κ (resample F z.1 z.2) = (κ z.1).map (T F z.1 z.2) at hz
    rw [hz, Measure.map_apply (ha.meas_state _ _ _) measurable_asym, he]
  refine ⟨h, ∫⁻ ω, κ ω Asym ∂μ ν, hmass.trans_eq ?_,
    ae_constant (κ.measurable_coe measurable_asym) (fun ω => prob_le_one) hi⟩
  have hd : (ρ : Measure (Ω × State)) = (μ ν) ⊗ₘ κ := by
    rw [← hρ]
    exact (Measure.disintegrate _ _).symm
  conv_lhs => rw [hd]
  exact Measure.compProd_apply (measurable_snd measurable_asym)

end
end FVGibbs.Metastate

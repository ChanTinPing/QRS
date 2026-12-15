import Response.SAT.GArc
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Response.SAT.Frame

variable {X J : Type} [MeasurableSpace X] {μ : Measure X} [Countable J]

theorem integrate_series (F : J → X → ℝ) (G : X → ℝ) {v : ℝ}
    (hi : ∀ i, Integrable (F i) μ)
    (hn : ∀ i, ∀ᵐ z ∂μ, 0 ≤ F i z)
    (hs : ∀ᵐ z ∂μ, HasSum (fun i => F i z) (G z))
    (ht : HasSum (fun i => ∫ z, F i z ∂μ) v) :
    Integrable G μ ∧ (∫ z, G z ∂μ) = v := by
  have hw : Summable fun i => ∫ z, ‖F i z‖ ∂μ :=
    ht.summable.congr fun i => integral_congr_ae
      ((hn i).mono fun _ hz => (Real.norm_of_nonneg hz).symm)
  have he : G =ᵐ[μ] fun z => ∑' i, F i z := hs.mono fun _ hz => hz.tsum_eq.symm
  have hlim : AEStronglyMeasurable G μ :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (f := fun s : Finset J => fun x => ∑ i ∈ s, F i x)
      (fun s => (integrable_finsetSum s fun i _ => hi i).1) hs
  refine ⟨⟨hlim,?_⟩,?_⟩
  · have hh (i : J) : ∫⁻ z, ‖F i z‖ₑ ∂μ = ‖∫ z, ‖F i z‖ ∂μ‖ₑ := by
      dsimp [enorm]
      rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
        Real.norm_of_nonneg (integral_nonneg (fun z => abs_nonneg (F i z)))]
      simp only [coe_nnnorm,Real.norm_eq_abs]
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (b := ∫⁻ z, ∑' i, ‖F i z‖ₑ ∂μ)
      (lintegral_mono_ae ?_) ?_
    · filter_upwards [he] with z hz
      rw [hz]
      exact enorm_tsum_le_tsum_enorm
    rw [lintegral_tsum (fun i => (hi i).1.enorm),funext hh]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2
      (NNReal.summable_coe.1 hw.abs))
  rw [integral_congr_ae he,← integral_tsum_of_summable_integral_norm hi hw]
  exact ht.tsum_eq
end Response.SAT.Frame

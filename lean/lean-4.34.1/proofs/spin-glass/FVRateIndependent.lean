module

public import FVRate
@[expose] public section

/-!
# Quantitative bounds with independent random priors

The outer probability space is unrestricted. The prior may depend on
the size and temperature. No integrability assumption on the weights
themselves is used.
-/

namespace FVRate
open MeasureTheory FiniteField ChainOrder SpinChain FVTerminal FVOrder Real
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ} {σ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]

theorem observable_measurable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (per : Bool) (β σ : ℝ) {p : Ω → Spin L → ℝ}
    (hp : ∀ x, Measurable (fun ω => p ω x)) (f : Spin L × Spin L → ℝ) :
    Measurable (fun ω => ∫ g, pair (Covariance.law (p ω) (energy per σ g) β) f
      ∂Measure.pi (fun _ : Edge L => ν)) := by
  let F (z : Ω × (Edge L → ℝ)) := pair (Covariance.law (p z.1) (energy per σ z.2) β) f
  have h : Measurable F := by
    have hp' (x : Spin L) : Measurable (fun z : Ω × (Edge L → ℝ) => p z.1 x) :=
      (hp x).comp measurable_fst
    unfold F pair Covariance.mean Covariance.base Covariance.law Covariance.norm Covariance.ray energy
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi (fun _ : Edge L => ν))).measurable

theorem absolute_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] (per : Bool)
    (β σ : ℝ) (hL : 0 < L) {p : Spin L → ℝ} (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    0 ≤ absolute ν per β σ p ∧ absolute ν per β σ p ≤ 1 := by
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ρ, hρ, htest⟩ := replicas ν per β σ hp hn
  have he : absolute ν per β σ p = ∫ z, |overlap z| ∂ρ := (htest _).symm
  rw [he]
  refine ⟨integral_nonneg (fun _ => abs_nonneg _), ?_⟩
  have h (z : Spin L × Spin L) : |overlap z| ≤ 1 :=
    mean_bound (X := site) (fun w i _ => abs_site w i) (Nat.zero_add L).le hL z
  exact (integral_mono Integrable.of_finite (integrable_const 1) h).trans_eq (by simp)

private theorem average {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {b : ℝ}
    (hm : Measurable f) (h : ∀ᵐ ω ∂μ, (0 ≤ f ω ∧ f ω ≤ 1) ∧ 1 - f ω ≤ b) :
    1 - (∫ ω, f ω ∂μ) ≤ b := by
  have hi : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable 1 (by
    filter_upwards [h] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1.1]
    exact hω.1.2)
  have hb := integral_mono_ae (integrable_const (1-b)) hi
    (h.mono fun _ hw => by linarith [hw.2])
  rw [integral_const, probReal_univ, one_smul] at hb
  linarith

theorem joint_independent (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ ∀ β ≥ B, ∀ L : ℕ, 0 < L →
      ∀ (per : Bool) {S : Type*} [MeasurableSpace S] (μ : Measure S)
        [IsProbabilityMeasure μ] (p : S → Spin L → ℝ), (∀ x, Measurable (fun ω => p ω x)) →
        (∀ᵐ ω ∂μ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) →
        1 - (∫ ω, absolute ν per β σ (p ω) ∂μ) ≤
          C * ((L:ℝ)^(-(1/2:ℝ)) + (log β)^(-(1/4:ℝ))) ∧
        1 - (∫ ω, square ν per β σ (p ω) ∂μ) ≤
          2*C * ((L:ℝ)^(-(1/2:ℝ)) + (log β)^(-(1/4:ℝ))) := by
  obtain ⟨C,B,hC,hB,h⟩ := joint hi hm hv hs hu
  refine ⟨C,B,hC,hB,?_⟩
  intro β hb L hL per S _ μ _ p hp hn
  constructor
  · exact average (observable_measurable ν per β σ hp (fun w => |overlap w|))
      (hn.mono fun ω hw => ⟨absolute_bounds ν per β σ hL hw.1 hw.2,
        (h β hb L hL per (p ω) hw.1 hw.2).1⟩)
  · exact average (observable_measurable ν per β σ hp (fun w => overlap w ^ 2))
      (hn.mono fun ω hw => ⟨bounds ν per β σ hL hw.1 hw.2,
        (h β hb L hL per (p ω) hw.1 hw.2).2⟩)

end
end FVRate

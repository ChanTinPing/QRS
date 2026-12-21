module

public import FVConditionalVariance
public import FVRateLoss
@[expose] public section

/-! # Crossing bound with a prescribed conditional standard deviation

Choose any bounded measurable set of positive mass p on which the disorder
has positive conditional variance τ². All dimensions, priors and distances
in the conclusion share one constant C. We obtain the original p⁻¹ estimate
without a random-support term.
-/

namespace FVConditional
open MeasureTheory Real FVCompare FiniteField Scales
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem rectangle (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) {S : Set ℝ} (hS : MeasurableSet S)
    {B : ℝ} (hb : ∀ x ∈ S, |x| ≤ B) (hp : 0 < ν.real S) (ht : 0 < variance ν S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
        {U I J : Type} [Fintype U] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
        {p : Ω → U → ℝ}, (∀ x, Measurable (fun ω => p ω x)) →
        (∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) →
        ∀ {β σ : ℝ}, 0 < β → 0 ≤ σ →
        ∀ {s : U → I → ℝ} {t : U → J → ℝ},
        (∀ x i, |s x i| = 1) → (∀ x j, |t x j| = 1) →
        ∀ {d : I × J → ℝ} {r R : ℝ}, 0 < r → (∀ e, r ≤ d e ∧ d e ≤ R) →
        (∫ ω, ∫ g, pair
          (Covariance.law (p ω) (fun x => ∑ e : I × J, β * (d e)^(-σ) * g e *
            (s x e.1 * t x e.2)) 1)
          (fun z => max (-(((Fintype.card I : ℝ)⁻¹ * ∑ i, s z.1 i * s z.2 i) *
            ((Fintype.card J : ℝ)⁻¹ * ∑ j, t z.1 j * t z.2 j))) 0)
          ∂Measure.pi (fun _ : I × J => ν) ∂κ) ≤
          (ν.real S)⁻¹ * D (√(variance ν S) * β * R^(-σ) *
            √((Fintype.card I : ℝ) * Fintype.card J)) +
            C * ((Fintype.card I : ℝ) * Fintype.card J) * β^3 * r^(-3*σ) := by
  obtain ⟨f,K,hf⟩ := release hi hm hv hS hb hp ht
  refine ⟨price ν f (√(ν.real S) * √(variance ν S)), price_pos _ _ _, ?_⟩
  intro Ω _ κ _ U I J _ _ _ _ _ p h₁ h₂ β σ hβ hσ s t hs ht' d r R hr hd
  refine (FVRateLoss.rectangle h₁ h₂ (crossing_of_shrink hf hi hm hv)
    hβ hσ hs ht' hr hd).trans (add_le_add ?_ le_rfl)
  let x := √(variance ν S) * β * R^(-σ) * √((Fintype.card I : ℝ) * Fintype.card J)
  have hR : 0 < R := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (I × J))
    exact (hr.trans_le (hd e).1).trans_le (hd e).2
  have hx : 0 < x := by unfold x; positivity
  rw [show √(ν.real S) * √(variance ν S) * β * R^(-σ) *
    √((Fintype.card I : ℝ) * Fintype.card J) = √(ν.real S) * x by unfold x; ring]
  exact (le_inv_mul_iff₀ hp).mpr (dilation hp measureReal_le_one hx)

end
end FVConditional

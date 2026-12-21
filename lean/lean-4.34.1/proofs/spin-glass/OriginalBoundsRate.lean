module

public import FVConditional
public import FVRateIndependent
@[expose] public section

/-!
# Original crossing and joint bounds

The displaced-variable comparison has no mask error. Restoring the
nonnegative terms yields (23) and (26) with the original parameters.
In both statements the prior is sampled independently of the couplings
in the inner integral, on an arbitrary outer probability space.
-/

namespace OriginalBounds
open MeasureTheory FiniteField Real Scales FVConditional SpinChain FVOrder
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem pad {p D E F : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (he : 0 ≤ E) (hf : 0 ≤ F) :
    p⁻¹ * D + E ≤ p⁻¹ * (D + E + F) := by
  have hh : 1 ≤ p⁻¹ := (one_le_inv₀ hp).mpr hp'
  rw [mul_add, mul_add]
  exact (add_le_add le_rfl (le_mul_of_one_le_left he hh)).trans
    (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hp.le) hf))

/-- Original (23). The two sizes are the cardinalities of I and J.
Here p = ν(S) and τ is the conditional standard deviation on S.
The second family of signs can be identically +1. -/
theorem rectangle (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) {S : Set ℝ} (hS : MeasurableSet S)
    {B : ℝ} (hb : ∀ x ∈ S, |x| ≤ B) (hp : 0 < ν.real S) (ht : 0 < variance ν S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
        {U I J : Type} [Fintype U] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
        {W : Ω → U → ℝ}, (∀ x, Measurable (fun ω => W ω x)) →
        (∀ᵐ ω ∂κ, (∀ x, 0 ≤ W ω x) ∧ ∑ x, W ω x ≠ 0) →
        ∀ {β σ : ℝ}, 0 < β → 0 ≤ σ →
        ∀ {s : U → I → ℝ} {t : U → J → ℝ},
        (∀ x i, |s x i| = 1) → (∀ x j, |t x j| = 1) →
        ∀ {d : I × J → ℝ} {r R : ℝ}, 0 < r → (∀ e, r ≤ d e ∧ d e ≤ R) →
        let m := (Fintype.card I : ℝ)
        let n := (Fintype.card J : ℝ)
        let M := m * n
        (∫ ω, ∫ g, pair
          (Covariance.law (W ω) (fun x => ∑ e : I × J, β * (d e)^(-σ) * g e *
            (s x e.1 * t x e.2)) 1)
          (fun z => max (-((m⁻¹ * ∑ i, s z.1 i * s z.2 i) *
            (n⁻¹ * ∑ j, t z.1 j * t z.2 j))) 0)
          ∂Measure.pi (fun _ : I × J => ν) ∂κ) ≤
          (ν.real S)⁻¹ * (D (√(variance ν S) * β * R^(-σ) * √M) +
            C * M * β^3 * r^(-3*σ) + C * √((m+n)/M)) := by
  obtain ⟨C,hC,H⟩ := FVConditional.rectangle hi hm hv hS hb hp ht
  refine ⟨C,hC,?_⟩
  intro Ω _ κ _ U I J _ _ _ _ _ W hW hn β σ hβ hσ s t hs ht' d r R hr hd m n M
  refine (H hW hn hβ hσ hs ht' hr hd).trans (pad hp measureReal_le_one ?_ ?_)
  · positivity
  · positivity

/-- Original (26), and its squared-overlap consequence. -/
theorem joint {σ : ℝ} (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ ∀ β ≥ B, ∀ L : ℕ, 0 < L →
      ∀ (per : Bool) {Ω : Type*} [MeasurableSpace Ω] (κ : Measure Ω)
        [IsProbabilityMeasure κ] (W : Ω → Spin L → ℝ), (∀ x, Measurable (fun ω => W ω x)) →
        (∀ᵐ ω ∂κ, (∀ x, 0 ≤ W ω x) ∧ ∑ x, W ω x ≠ 0) →
        1 - (∫ ω, FVRate.absolute ν per β σ (W ω) ∂κ) ≤
          C * ((L:ℝ)^(-(1/2:ℝ)) + β^(-(1/4:ℝ)) + (log β)^(-(1/4:ℝ))) ∧
        1 - (∫ ω, square ν per β σ (W ω) ∂κ) ≤
          2*C * ((L:ℝ)^(-(1/2:ℝ)) + β^(-(1/4:ℝ)) + (log β)^(-(1/4:ℝ))) := by
  obtain ⟨C,B,hC,hB,H⟩ := FVRate.joint_independent hi hm hv hs hu
  refine ⟨C,B,hC,hB,?_⟩
  intro β hb L hL per Ω _ κ _ W hW hn
  obtain ⟨h₁,h₂⟩ := H β hb L hL per κ W hW hn
  have hβ : 0 < β := zero_lt_one.trans (hB.trans_le hb)
  have he : (L:ℝ)^(-(1/2:ℝ)) + (log β)^(-(1/4:ℝ)) ≤
      (L:ℝ)^(-(1/2:ℝ)) + β^(-(1/4:ℝ)) + (log β)^(-(1/4:ℝ)) :=
    add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left he hC.le),
    h₂.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩

end
end OriginalBounds

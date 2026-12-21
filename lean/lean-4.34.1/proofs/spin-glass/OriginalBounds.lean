module

public import OriginalBoundsRate
public import OriginalBoundsScale
@[expose] public section

/-!
# Original large-scale bound (25)

For the two prescribed distances every parent above the original
cutoff uses the target length x and ⌈N/x⌉ children. The coefficient
in the argument of D is the standard deviation conditional on S.
The constants and temperature threshold are fixed before choosing
the interval and the independent prior.
-/

namespace OriginalBounds
open MeasureTheory Real FiniteField Scales SpinChain FVFlexible FVConditional
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem large (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) {S : Set ℝ} (hS : MeasurableSet S)
    {K : ℝ} (hk : ∀ x ∈ S, |x| ≤ K) (hp : 0 < ν.real S) (ht : 0 < variance ν S)
    {σ ε h : ℝ} (hs : 1/2 < σ) (hε : 0 < ε) (hu : ε < min (1/3) (1-σ))
    (hh : 0 < h) (hh' : h < (1-3*ε)/(3*σ)) :
    ∃ C C' B : ℝ, 0 < C ∧ 0 < C' ∧ 1 ≤ B ∧ 0 < decay σ ε h ∧
      ∀ β ≥ B, ∀ {L s N : ℕ}, 0 < N → s+N ≤ L → cutoff β σ ε < N →
        ∀ (per : Bool) {Ω : Type*} [MeasurableSpace Ω] (κ : Measure Ω)
          [IsProbabilityMeasure κ] (W : Ω → Spin L → ℝ),
          (∀ y, Measurable (fun ω => W ω y)) →
          (∀ᵐ ω ∂κ, (∀ y, 0 ≤ W ω y) ∧ ∑ y, W ω y ≠ 0) →
          let x := target N β σ ε
          let η := decay σ ε h
          let τ := √(variance ν S)
          let H := √(C * D (τ * x^ε / 4) + C * x^(-η))
          (∫ ω, ∫ g, pair (Covariance.law (W ω) (energy per σ g) β)
            (fun z => splitLoss x s N (site z)) ∂Measure.pi (fun _ : Edge L => ν) ∂κ) ≤ H ∧
            H ≤ C' * (log x)^(-(1/4:ℝ)) := by
  obtain ⟨R,k,hr⟩ := release hi hm hv hS hk hp ht
  let p := ν.real S
  let τ := √(variance ν S)
  let c := FVCompare.price ν R (√p * τ)
  let η := decay σ ε h
  have hσ : 0 < σ := by linarith
  have he := lt_min_iff.mp hu
  have hη : 0 < η := decay_pos hσ he.2 hh hh'
  have hc : 0 < c := FVCompare.price_pos _ _ _
  have hC := coeff_pos hp hc
  have hC' : 0 < logCoeff (coeff p c) c ε η := by
    unfold logCoeff p
    positivity
  obtain ⟨B,hB,hlog⟩ := log_threshold hε p τ
  refine ⟨coeff p c, logCoeff (coeff p c) c ε η, B, hC, hC', hB, hη, ?_⟩
  intro β hb L s N hn hL hT per Ω _ κ _ W hW hw x
  have hb' : 1 ≤ β := hB.trans hb
  have hβ : 0 < β := zero_lt_one.trans_le hb'
  have hx : √β < x := above_cutoff hσ (by linarith [he.1]) hβ hT
  have hx₁ : 1 ≤ x := (Real.one_le_sqrt.mpr hb').trans hx.le
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  obtain ⟨hl,hl',hf,hf'⟩ := hlog β hb x hx.le
  have ha : η ≤ 1-3*ε-3*σ*h :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : η ≤ min h ((1-ε)/σ - 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hτ : 0 < τ := sqrt_pos_of_pos ht
  have hτ' : 0 < √p * τ := mul_pos (sqrt_pos_of_pos hp) hτ
  have H₁ := FVFlexible.power per hW hw (FVCompare.crossing_of_shrink hr hi hm hv)
    hσ hτ' hc hb' hn hL he.2 (show x = target N β σ ε by rfl) hx₁ h
  have H₂ := (power_cap hτ' hc hx₀ hε hη ha (le_min_iff.mp h₂).1
    (le_min_iff.mp h₂).2 hl hl' hf').1
  have H₃ := (power_cap hτ hc hx₀ hε hη ha (le_min_iff.mp h₂).1
    (le_min_iff.mp h₂).2 hl hl' hf).2
  exact ⟨H₁.trans (H₂.trans (strength_bound hp measureReal_le_one hc hτ hx₀ ε η)),
    log_bound hC hc hx₀ hl H₃⟩

end
end OriginalBounds

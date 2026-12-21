module

public import FVRateScale
public import FVOrder
@[expose] public section

/-!
# A joint quantitative estimate for finite-variance disorder

The same constants work for all deterministic priors of positive total
weight, all positive volumes, and both boundary conventions.
-/

namespace FVRate
open MeasureTheory FiniteField ChainOrder SpinChain FVTerminal FVOrder Real
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ} {σ : ℝ}

def absolute (ν : Measure ℝ) (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) :=
  ∫ g, pair (Covariance.law p (energy per σ g) β)
    (fun w => |overlap w|) ∂Measure.pi (fun _ : Edge L => ν)

theorem joint (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ ∀ β ≥ B, ∀ L : ℕ, 0 < L →
      ∀ (per : Bool) (p : Spin L → ℝ), (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
        1 - absolute ν per β σ p ≤
          C * ((L:ℝ)^(-(1/2:ℝ)) + (log β)^(-(1/4:ℝ))) ∧
        1 - square ν per β σ p ≤
          2*C * ((L:ℝ)^(-(1/2:ℝ)) + (log β)^(-(1/4:ℝ))) := by
  obtain ⟨τ,C,hτ,hC,hcross⟩ := FVCompare.crossing hi hm hv
  obtain ⟨A,hA,hend⟩ := terminal ν hi hm hv
  obtain ⟨B,hB,h⟩ := joint_scale hs hu hτ hC hA
  refine ⟨coeff σ C A, B, (by linarith [coeff_le hs hu hA C]), hB, ?_⟩
  intro β hβ L hl per p hp hn
  have hb : 0 < β := lt_of_lt_of_le zero_lt_one (hB.le.trans hβ)
  have hs' : 0 ≤ σ := by linarith
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ρ, hρ, htest⟩ := replicas ν per β σ hp hn
  have hpair : FVStep.Pairs ρ site β σ τ C L := by
    intro s n a m z k r he' ha haz hz hm' hk hr hl' hu'
    rw [htest]
    exact FVRectangle.rectangle per hb hs' hcross hp hn he' ha haz hz hm' hk hr hl' hu'
  have hterminal : FVStep.Ends ρ site β σ A L := by
    intro s n hn' hes
    rw [deficit, integral_sub (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, htest]
    exact hend hn' hes hb hs' per p hp hn
  have hx (w : Spin L × Spin L) (i : ℕ) (_ : i < L) := abs_site w i
  have hδ := h β hβ L hl ρ site hx hpair hterminal
  constructor
  · have habs : absolute ν per β σ p = ∫ z, |overlap z| ∂ρ := (htest _).symm
    rw [habs]
    rw [deficit, integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul] at hδ
    exact hδ
  have heq : square ν per β σ p = ∫ z, overlap z ^ 2 ∂ρ := (htest _).symm
  have hh : (∫ z, 1 - overlap z ^ 2 ∂ρ) ≤ ∫ z, 2 * (1 - |overlap z|) ∂ρ := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro z
    change 1 - overlap z ^ 2 ≤ 2 * (1 - |overlap z|)
    nlinarith [sq_nonneg (1 - |overlap z|), sq_abs (overlap z)]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_const_mul] at hh
  rw [heq]
  exact hh.trans ((mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end
end FVRate

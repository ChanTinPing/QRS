module

public import FVCompareSpec
public import FVCompareField
@[expose] public section

/-!
# Finite-variance crossing bound

The common Gaussian component is present on every edge. Coupling each
replacement with the original variable avoids a random support loss.
-/

namespace FVCompare
open MeasureTheory Real FiniteField
noncomputable section

variable {U I J : Type} [Fintype I] [Fintype J]

private theorem tensor (s : U → I → ℝ) (t : U → J → ℝ) (x y : U) :
    q (fun u (e : I × J) => (s u e.1 * t u e.2) /
      √((Fintype.card I : ℝ) * Fintype.card J)) x y =
      ((Fintype.card I : ℝ)⁻¹ * ∑ i, s x i * s y i) *
      ((Fintype.card J : ℝ)⁻¹ * ∑ j, t x j * t y j) := by
  calc
    _ = ((∑ i, s x i*s y i) * (∑ j, t x j*t y j)) /
        (√((Fintype.card I : ℝ) * Fintype.card J))^2 := by
      rw [q, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sq_sqrt (by positivity)]
      ring

theorem crossing_of_shrink {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r : ℝ → ℝ} {τ K : ℝ} (hr : Shrink ν r τ K) (hi : Integrable id ν)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    Crossing ν τ (price ν r τ) := by
  intro U I J _ _ _ _ _ p s t hp hn hs ht c a b ha hc
  let M := (Fintype.card I : ℝ) * Fintype.card J
  let A (u : U) (e : I × J) := s u e.1 * t u e.2
  let B (u : U) (e : I × J) := A u e / √M
  have hM : 0 < M := by unfold M; positivity
  have hM' := sqrt_pos_of_pos hM
  have hA (u : U) (e : I × J) : |A u e| = 1 := by
    unfold A
    rw [abs_mul, hs, ht, one_mul]
  have hB (u : U) : ∑ e, (B u e)^2 ≤ 1 := by
    have hs' (e : I × J) : (B u e)^2 = 1 / M := by
      unfold B
      rw [div_pow, sq_sqrt hM.le, ← sq_abs, hA, one_pow]
    simp only [hs', Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
      Nat.cast_mul]
    change M * (1 / M) ≤ 1
    rw [mul_one_div, div_self hM.ne']
  have hd (u : U) (e : I × J) : τ*a*A u e = τ*a*√M * B u e := by
    unfold B
    field_simp
  have h := image_comparison hr hi hm hv hp hn (fun u e => (hA u e).le)
    ha hc hd hB (mul_pos (mul_pos hr.pos ha) hM')
  have he : negQ B = fun z : U × U =>
      max (-(((Fintype.card I : ℝ)⁻¹ * ∑ i, s z.1 i * s z.2 i) *
        ((Fintype.card J : ℝ)⁻¹ * ∑ j, t z.1 j * t z.2 j))) 0 := by
    funext z
    unfold negQ B A M
    rw [tensor]
  rw [he, Fintype.card_prod, Nat.cast_mul] at h
  exact h

theorem crossing {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable id ν)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧ Crossing ν τ C := by
  obtain ⟨r,τ,K,hr⟩ := shrink hi hv
  exact ⟨τ, price ν r τ, hr.pos, price_pos _ _ _, crossing_of_shrink hr hi hm hv⟩

end
end FVCompare

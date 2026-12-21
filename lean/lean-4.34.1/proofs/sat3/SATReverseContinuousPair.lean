module

public import SATReverseContinuousForward
@[expose] public section

/-! Continuous form of XXV (6), with the second centering value drawn
under the very same conditional forward cavity law, not a new tilted
law. -/
noncomputable section
open MeasureTheory Filter Set
namespace Response.SATModel.ReverseReport

theorem continuous_forward_paid_pair {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (y z : Z → ℝ) (hy : Measurable y) (hz : Measurable z)
    (hb : ∀ᵐ ω ∂μ,(0≤y ω ∧ y ω≤1) ∧ (0≤z ω ∧ z ω≤1))
    (ξ : Measure InteriorField) [IsProbabilityMeasure ξ]
    (hH : Integrable fieldInverse ξ) (h8 : Integrable (fun x => (fieldInverse x)^8) ξ) :
    let f := meanCompatCavity μ y
    let g := meanCompatCavity μ z
    (∫ x,paidRelativeDensity (f x) (g x) (∫ x,f x ∂ξ) (∫ x,g x ∂ξ) ∂ξ) ≤
      4*(∫ x,fieldInverse x ∂ξ) *
        (∫ p : InteriorField × InteriorField, (testB p.1 p.2)^8 *
          |p.1.val-p.2.val|^2 ∂ξ.prod ξ) * (displacementInt μ y z)^2 := by
  let f := meanCompatCavity μ y
  let g := meanCompatCavity μ z
  let L := ∫ x,paidRelativeDensity (f x) (g x) (∫ x,f x ∂ξ) (∫ x,g x ∂ξ) ∂ξ
  let H := ∫ x,fieldInverse x ∂ξ
  let D := displacementInt μ y z
  let w := fun p : InteriorField × InteriorField => (testB p.1 p.2)^8 * |p.1.val-p.2.val|^2
  have hi : Integrable w (ξ.prod ξ) := by
    have hh : Measurable (fun p : InteriorField × InteriorField => p.1.val-p.2.val) :=
      (measurable_subtypeVal.comp measurable_fst).sub (measurable_subtypeVal.comp measurable_snd)
    have hh' : Measurable (fun p : InteriorField × InteriorField => |p.1.val-p.2.val|) := by
      simpa only [Real.norm_eq_abs] using hh.norm
    have hm : Measurable w :=
      ((((fieldInverse_measurable.comp measurable_fst).max
        (fieldInverse_measurable.comp measurable_snd)).pow_const 8).mul (hh'.pow_const 2))
    refine ((h8.comp_fst ξ).add (h8.comp_snd ξ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h0 : 0≤testB p.1 p.2 := (fieldInverse_nonneg p.1).trans (le_max_left _ _)
    have h1 : |p.1.val-p.2.val|≤1 := abs_le.mpr
      ⟨by linarith [p.1.property.1,p.2.property.2.le],by linarith [p.1.property.2.le,p.2.property.1]⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg h0 _) (sq_nonneg _))]
    refine (mul_le_of_le_one_right (pow_nonneg h0 _) (pow_le_one₀ (abs_nonneg _) h1)).trans ?_
    change (max (fieldInverse p.1) (fieldInverse p.2))^8 ≤ (fieldInverse p.1)^8+(fieldInverse p.2)^8
    rcases le_total (fieldInverse p.1) (fieldInverse p.2) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (fieldInverse_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (fieldInverse_nonneg _) _)
  have hp (t : InteriorField) : L ≤ ((4*H)*D^2)*(∫ x,w (x,t) ∂ξ) := by
    have h := continuous_forward_fixed_center μ y z hy hz hb ξ hH h8 t
    dsimp only at h
    change L ≤ ((4*H)*(∫ x, w (x,t) ∂ξ))*D^2 at h
    convert h using 1 ; ring
  change L ≤ (4*H)*(∫ p,w p ∂ξ.prod ξ)*D^2
  calc
    _ = ∫ _t : InteriorField,L ∂ξ := by simp
    _ ≤ ∫ t,((4*H)*D^2)*(∫ x,w (x,t) ∂ξ) ∂ξ :=
      integral_mono (integrable_const _) (hi.integral_prod_right.const_mul _) hp
    _ = _ := by
      rw [integral_const_mul,← integral_prod_symm w hi]
      ring

#print axioms continuous_forward_paid_pair
end Response.SATModel.ReverseReport

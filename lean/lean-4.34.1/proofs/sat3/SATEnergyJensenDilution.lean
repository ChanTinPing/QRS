module

public import SATEnergyActualNorthCalibration
@[expose] public section

/-!
# One-moment dilution replaces the three-scale Hermite envelope

After actual independent complementary Poisson thinning, the
reverse-report proof needs a bound on its diluted no-hit product.
This elementary Jensen inequality only uses the first moment.
No certificate for the original sharper .974 bound is changed.
-/
noncomputable section
open scoped Classical
open MeasureTheory
namespace Response.SATModel.EnergyBridge

theorem inverseCube_tangent (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    1/(1+b)^3 - 3*(a-b)/(1+b)^4 ≤ 1/(1+a)^3 := by
  have ha' : 0<1+a := by positivity
  have hb' : 0<1+b := by positivity
  have hp : 0 ≤ ((1+a)-(1+b))^2*(3*(1+a)^2+2*(1+a)*(1+b)+(1+b)^2) := by positivity
  have hpoly :
      (1+b)^4 - ((1+b)-3*(a-b))*(1+a)^3 =
        ((1+a)-(1+b))^2*(3*(1+a)^2+2*(1+a)*(1+b)+(1+b)^2) := by ring
  have h : ((1+b)-3*(a-b))*(1+a)^3 ≤ (1+b)^4 := by linarith
  calc
    _ = ((1+b)-3*(a-b))/(1+b)^4 := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (pow_pos hb' 4) (pow_pos ha' 3)).mpr (by simpa only [one_mul] using h)

theorem inverseCube_dilated_mean {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hm : Measurable Z)
    (hZ : ∀ z,Z z ∈ Set.Icc 0 1) {u q : ℝ} (hu : 0≤u) (hq : 0<q)
    (hμ : (∫ z,Z z ∂μ) ≤ q) :
    1/(1+u)^3 ≤ ∫ z,1/(1+u/q*Z z)^3 ∂μ := by
  let a := fun z => u/q*Z z
  let tangent := fun z => 1/(1+u)^3 - (3/(1+u)^4)*(a z-u)
  let f := fun z => 1/(1+a z)^3
  have hq0 : 0≤u/q := div_nonneg hu hq.le
  have hA (z : Ω) : 0≤a z := mul_nonneg hq0 (hZ z).1
  have ha : Integrable a μ := (NorthRoundState.integrable_unit_variable μ hm hZ).const_mul _
  have hT : Integrable tangent μ := (integrable_const _).sub ((ha.sub (integrable_const _)).const_mul _)
  have hf : Integrable f μ := by
    refine NorthRoundState.integrable_unit_variable μ ?_ (fun z => ?_)
    · have hma : Measurable a := measurable_const.mul hm
      have hd : Measurable (fun z : Ω => (1+a z)^3) :=
        (measurable_const.add hma).pow_const (3 : ℕ)
      have hm1 : Measurable (fun _ : Ω => (1 : ℝ)) := measurable_const
      change Measurable (fun z : Ω => 1/(1+a z)^3)
      exact hm1.div hd
    · have hp : 1 ≤ (1+a z)^3 := one_le_pow₀ (by linarith [hA z])
      exact ⟨div_nonneg (by norm_num) (by linarith),(div_le_one (by linarith)).mpr hp⟩
  apply le_trans _ (integral_mono hT hf (fun z => ?_))
  · change _ ≤ ∫ z,tangent z ∂μ
    have hi : (∫ z,tangent z ∂μ) = 1/(1+u)^3 - (3/(1+u)^4)*((∫ z,a z ∂μ)-u) := by
      calc
        _ = (∫ _ : Ω,1/(1+u)^3 ∂μ) - (∫ z,(3/(1+u)^4)*(a z-u) ∂μ) :=
          integral_sub (integrable_const _) ((ha.sub (integrable_const u)).const_mul _)
        _ = (∫ _ : Ω,1/(1+u)^3 ∂μ) - (3/(1+u)^4)*(∫ z,a z-u ∂μ) :=
          congrArg (fun x : ℝ => (∫ _ : Ω,1/(1+u)^3 ∂μ) - x) (integral_const_mul _ _)
        _ = _ := by
          have hsub : (∫ z,a z-u ∂μ) = (∫ z,a z ∂μ) - ∫ _ : Ω,u ∂μ :=
            integral_sub ha (integrable_const u)
          rw [hsub]
          simp
    rw [hi]
    have he : (∫ z,a z ∂μ) ≤ u := by
      unfold a
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hμ hq0).trans_eq (div_mul_cancel₀ u hq.ne')
    have hs : (3/(1+u)^4)*(∫ z,a z ∂μ-u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he)
    linarith
  · have h := inverseCube_tangent (a z) u (hA z) hu
    convert h using 2
    ring

#print axioms inverseCube_tangent
#print axioms inverseCube_dilated_mean
end Response.SATModel.EnergyBridge

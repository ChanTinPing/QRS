module

public import SATEnergyAVRelayRows
public import SATEnergyRelay
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# North’s witness is integrable against the true soft mass

The exact field identities make the geometric envelope null-safe:
for every positive pair of survival arms, U<1, C/(1-U)=D≤1.
Thus the same North witness used by the certified actual coefficient
row has H≥1, HC≤1. No separate inverse-field moment hypothesis is
needed for this part of the repair estimate.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset MeasureTheory Response.ER

theorem physical_fieldW_pos {A D : ℝ} (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) :
    0 < fieldW A D := by
  unfold fieldW
  linarith only [hA.1,mul_nonneg hD.1.le (sub_nonneg.mpr hA.2)]

theorem physical_one_sub_U (A D : ℝ) (hW : fieldW A D ≠ 0) :
    1-fieldU A D = A/fieldW A D := by
  unfold fieldU
  field_simp [hW]
  unfold fieldW
  ring

theorem physical_fieldU_range {A D : ℝ} (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) :
    fieldU A D ∈ Set.Ico 0 1 := by
  have hW := physical_fieldW_pos hA hD
  have hP : 0 < 1-fieldU A D := by
    rw [physical_one_sub_U A D hW.ne']
    exact div_pos hA.1 hW
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hA.2) hD.1.le) hW.le,
    sub_pos.mp hP⟩

theorem physical_fieldC_over_one_sub_U {A D : ℝ}
    (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) :
    fieldC A D/(1-fieldU A D) = D := by
  have hW := physical_fieldW_pos hA hD
  rw [physical_one_sub_U A D hW.ne',fieldC,div_div_div_cancel_right₀ hW.ne']
  exact mul_div_cancel_left₀ _ hA.1.ne'

theorem physical_fieldU_plus_C {A D : ℝ} (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) :
    fieldU A D+fieldC A D ≤ 1 := by
  have hW := physical_fieldW_pos hA hD
  have hc := physical_fieldC_over_one_sub_U hA hD
  have hu := (physical_fieldU_range hA hD).2
  have hle : fieldC A D ≤ 1-fieldU A D := (div_le_one (sub_pos.mpr hu)).mp (hc.trans_le hD.2)
  linarith only [hle]

def northWitnessEval (x : ℝ) : ℝ := ∑' n, schurWitness n*x^n

theorem northWitnessEval_range {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    northWitnessEval x ∈ Set.Icc 1 ((1-x)⁻¹) := by
  have hg := hasSum_geometric_of_lt_one hx.1 hx.2
  have hh (n : ℕ) : schurWitness n ∈ Set.Icc 0 1 := by
    rw [northWitness_eq_scaled]
    refine ⟨div_nonneg (Int.cast_nonneg (Response.SATSign.Schur.vInt_pos n).le) (by norm_num),?_⟩
    apply (div_le_one (by norm_num : (0:ℝ)<10000)).mpr
    have hn := Response.SATSign.Schur.vInt_anti (Nat.zero_le n)
    have h0 : Response.SATSign.Schur.vInt 0 = 10000 := by decide
    rw [h0] at hn
    exact_mod_cast hn
  have hp (n : ℕ) : 0 ≤ schurWitness n*x^n := mul_nonneg (hh n).1 (pow_nonneg hx.1 _)
  have hle (n : ℕ) : schurWitness n*x^n ≤ x^n := mul_le_of_le_one_left (pow_nonneg hx.1 _) (hh n).2
  have hs := Summable.of_nonneg_of_le hp hle hg.summable
  refine ⟨?_,(hs.tsum_le_tsum hle hg.summable).trans_eq hg.tsum_eq⟩
  have h0 := hs.le_tsum (0:ℕ) (fun n _ => hp n)
  simpa only [northWitnessEval,schurWitness,show 0 < 10 by decide,dite_true,show schurHead ⟨0,by decide⟩ = 1 by
    norm_num [schurHead],pow_zero,mul_one] using h0

theorem northWitness_times_C {A D : ℝ} (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) :
    northWitnessEval (fieldU A D)*fieldC A D ≤ 1 := by
  have hW := physical_fieldW_pos hA hD
  have hC : 0 ≤ fieldC A D := div_nonneg (mul_nonneg hA.1.le hD.1.le) hW.le
  refine (mul_le_mul_of_nonneg_right (northWitnessEval_range (physical_fieldU_range hA hD)).2 hC).trans ?_
  rw [mul_comm,← div_eq_mul_inv,physical_fieldC_over_one_sub_U hA hD]
  exact hD.2

/-- Single-round implication under the actual measured branch law. The
one-step request inequality itself is a separate graph/tree construction. -/
theorem measured_weighted_request_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H C G B : Ω → ℝ) {δ ρ : ℝ}
    (hH : ∀ᵐ x ∂μ, 1 ≤ H x) (hG : ∀ᵐ x ∂μ, 0 ≤ G x)
    (hHC : ∀ᵐ x ∂μ, H x*C x ≤ 1) (hB : ∀ᵐ x ∂μ, B x ≤ ρ*H x)
    (iG : Integrable G μ) (iHC : Integrable (fun x => H x*C x) μ)
    (iHG : Integrable (fun x => H x*G x) μ) (iGB : Integrable (fun x => G x*B x) μ)
    (hδ : 0 ≤ δ) (hρ : ρ < 1)
    (step : (∫ x,H x*G x ∂μ) ≤ (δ/2)*(∫ x,H x*C x ∂μ)+(∫ x,G x*B x ∂μ)) :
    (∫ x,G x ∂μ) ≤ δ/(2*(1-ρ)) := by
  have hc : (∫ x,H x*C x ∂μ) ≤ 1 := by
    exact (integral_mono_ae iHC (integrable_const _) hHC).trans_eq (by simp)
  have hg : (∫ x,G x ∂μ) ≤ ∫ x,H x*G x ∂μ := by
    apply integral_mono_ae iG iHG
    filter_upwards [hH,hG] with x h₁ h₂
    exact (mul_le_mul_of_nonneg_right h₁ h₂).trans_eq' (by rw [one_mul])
  have he : (∫ x,G x*B x ∂μ) ≤ ρ*(∫ x,H x*G x ∂μ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae iGB (iHG.const_mul ρ) ?_
    filter_upwards [hG,hB] with x hp hx
    exact (mul_le_mul_of_nonneg_left hx hp).trans_eq (by ring)
  have hh := step.trans (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) he)
  apply (le_div_iff₀ (show 0 < 2*(1-ρ) by positivity)).mpr
  nlinarith only [hh,mul_le_mul_of_nonneg_right hg (show 0 ≤ 2*(1-ρ) by positivity)]

#print axioms physical_fieldC_over_one_sub_U
#print axioms northWitness_times_C
#print axioms measured_weighted_request_bound
end Response.SATModel.EnergyBridge

module

public import SATDotJointGram
public import SATDotMomentCurves
@[expose] public section

/-! Checked reduction from an actual jointly calibrated Gram budget to one
linear budget for squared-moment defects on a smaller finite rectangle. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Finset
open Response.ER (Law UnitInterval)
open Response.SAT

def gramOldMoment (ρ : Law) (k : ℕ) : ℝ :=
  ∫ x : UnitInterval, x.val^k ∂ρ.toMeasure

theorem gramOldMoment_nonneg (ρ : Law) (k : ℕ) : 0 ≤ gramOldMoment ρ k :=
  integral_nonneg fun x => pow_nonneg x.property.1 k

theorem calibrated_gram_moment {ρ : Law} {ν : ChannelLaw}
    (hcal : Calibrated ρ ν) (s t : ℕ) :
    gramOldMoment ρ (s+t) ≤ mixed ν s t := by
  let f (x : UnitInterval) : ℝ := x.val^(s+t)
  let g (x : UnitInterval) : ℝ := (s:ℝ)*x.val^(s-1+t)
  have hf : Continuous f := continuous_subtypeVal.pow _
  have hg : Continuous g := continuous_const.mul (continuous_subtypeVal.pow _)
  have hb (x : UnitInterval) : |g x|≤(s:ℝ) := by
    unfold g
    have h₁ : 0≤(s:ℝ)*x.val^(s-1+t) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg x.property.1 _)
    rw [abs_of_nonneg h₁]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ x.property.1 x.property.2)
  obtain ⟨hG,hG0⟩ := weighted_cancel hcal hg.measurable hb
  have hI : Integrable (fun u : Input => f u.1) ν.toMeasure :=
    compact_int (hf.comp continuous_fst)
  have hJ : Integrable (fun u : Input => u.2.val^s*u.1.val^t) ν.toMeasure :=
    compact_int (by fun_prop)
  have hh (u : Input) : f u.1+(u.2.val-u.1.val)*g u.1≤u.2.val^s*u.1.val^t := by
    have ht := mul_le_mul_of_nonneg_right
      (pow_lower_tangent u.2.property.1 u.1.property.1 s) (pow_nonneg u.1.property.1 t)
    unfold f g
    rw [pow_add,pow_add]
    linear_combination ht
  have h := integral_mono (hI.add hG) hJ hh
  change (∫ u : Input, f u.1+(u.2.val-u.1.val)*g u.1 ∂ν.toMeasure)≤_ at h
  rw [integral_add hI hG,hG0,add_zero,(hcal f hf).1] at h
  exact h

private theorem jointCoeff_nonneg (s t : ℕ) : 0≤jointCoeff s t :=
  mul_nonneg (postCoeff_nn s) (halfCoeff_mem t).1

def jointDefect (ρ : Law) (ν : ChannelLaw) (s t : ℕ) : ℝ :=
  (mixed ν (s+2) t)^2 - (gramOldMoment ρ (s+2+t))^2

theorem jointDefect_nonneg {ρ : Law} {ν : ChannelLaw}
    (hcal : Calibrated ρ ν) (s t : ℕ) : 0≤jointDefect ρ ν s t :=
  sub_nonneg.mpr (pow_le_pow_left₀ (gramOldMoment_nonneg ρ _)
    (calibrated_gram_moment hcal (s+2) t) 2)

/-- The rounded weights and actual old lower moments can be charged using
the same small rectangle. No enlarged padding rectangle is necessary. -/
theorem joint_rounded_defect {ρ : Law} {ν : ChannelLaw} (hr : Regular ρ)
    (hc : Calibrated ρ ν) (S T : ℕ)
    (β : ℕ→ℕ→ℝ) (oldLower : ℕ→ℝ)
    (hβ : ∀ s∈range S, ∀ t∈range T, 0≤β s t ∧ β s t≤jointCoeff s t)
    (hOld : ∀ k, 0≤oldLower k ∧ oldLower k≤gramOldMoment ρ k) :
    (∑ s∈range S, ∑ t∈range T, β s t * jointDefect ρ ν s t) ≤ gramDiagonal ν -
      (∑ s∈range S, ∑ t∈range T, β s t*(oldLower (s+2+t))^2) := by
  have h1 : (∑ s∈range S, ∑ t∈range T, β s t*(mixed ν (s+2) t)^2) ≤
      ∑ s∈range S, ∑ t∈range T, jointCoeff s t*(mixed ν (s+2) t)^2 :=
    sum_le_sum fun s hs => sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_right (hβ s hs t ht).2 (sq_nonneg _)
  have h2 : (∑ s∈range S, ∑ t∈range T, β s t*(oldLower (s+2+t))^2) ≤
      ∑ s∈range S, ∑ t∈range T, β s t*(gramOldMoment ρ (s+2+t))^2 :=
    sum_le_sum fun s hs => sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hOld _).1 (hOld _).2 2) (hβ s hs t ht).1
  have h3 := h1.trans (joint_gram_budget hr hc S T)
  simp only [jointDefect,mul_sub,Finset.sum_sub_distrib]
  linarith only [h2,h3]

#print axioms joint_rounded_defect

#print axioms calibrated_gram_moment
#print axioms jointDefect_nonneg
end Response.SATSign.DotMoment

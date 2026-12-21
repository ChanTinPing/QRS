module

public import TrueFourCycleIndependentOffFreshNativeSignedCoefficient
public import BookPrivateCavitySameMStaticTrueDegreeGateActualOffPath
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section

/-- Intrinsic regular survival factors and the two terminal-mark
failure factors may share this log-ratio budget. The sign is retained
throughout, and none of the Bernoulli atoms is inverted. -/
theorem off_fresh_regular_factor_log_budget {I : Type*} (A : Finset I)
    (P Q r : I→ℝ) (B : ℝ) (hB : 0≤B)
    (hQ : ∀ i∈A,0≤Q i)
    (hRatio : ∀ i∈A,P i=Q i*Real.exp (r i))
    (hAbs : ∑ i∈A,|r i|≤B) :
    |(∏ i∈A,P i)-(∏ i∈A,Q i)|≤
      (Real.exp B-1)*(∏ i∈A,Q i) := by
  let R := ∑ i∈A,r i
  let W := ∏ i∈A,Q i
  have hW : 0≤W := prod_nonneg hQ
  have hR : |R|≤B := (abs_sum_le_sum_abs _ _).trans hAbs
  have hExp : Real.exp R≤Real.exp B := Real.exp_le_exp.mpr (abs_le.mp hR).2
  have hLow : Real.exp (-B)≤Real.exp R := Real.exp_le_exp.mpr (abs_le.mp hR).1
  have hSym : 1-Real.exp (-B)≤Real.exp B-1 := by
    have hZ : Real.exp B*Real.exp (-B)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    have hPos : 0≤(Real.exp B-1)*(1-Real.exp (-B)) :=
      mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hB))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    nlinarith only [hPos,hZ]
  have hClose : |Real.exp R-1|≤Real.exp B-1 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hEq : (∏ i∈A,P i)=W*Real.exp R := by
    calc
      _ = ∏ i∈A,Q i*Real.exp (r i) := prod_congr rfl hRatio
      _ = _ := by rw [prod_mul_distrib,←Real.exp_sum]
  rw [hEq]
  change |W*Real.exp R-W|≤(Real.exp B-1)*W
  rw [show W*Real.exp R-W=(Real.exp R-1)*W by ring,abs_mul,abs_of_nonneg hW]
  exact mul_le_mul_of_nonneg_right hClose hW

/-- Same selected-clock law for both densities, so a pointwise
relative factor budget can be paid under one common fork integral. -/
theorem off_fresh_signed_density_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F Q : X→ℝ) (s η : ℝ)
    (hF : Integrable F μ) (hQ : Integrable Q μ)
    (hEta : ∀ᵐ x ∂μ,|F x-s*Q x|≤η*Q x) :
    |(∫ x,F x ∂μ)-s*(∫ x,Q x ∂μ)|≤η*(∫ x,Q x ∂μ) := by
  have hG : Integrable (fun x=>F x-s*Q x) μ := hF.sub (hQ.const_mul s)
  have hI := integral_mono_ae hG.abs (hQ.const_mul η) hEta
  rw [integral_const_mul] at hI
  calc
    _ = |∫ x,(F x-s*Q x) ∂μ| := by
      rw [integral_sub hF (hQ.const_mul s),integral_const_mul]
    _ ≤ ∫ x,|F x-s*Q x| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := hI

#print axioms off_fresh_regular_factor_log_budget
#print axioms off_fresh_signed_density_integral
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

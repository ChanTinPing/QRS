module

public import TrueFourCycleEffectiveSignedResourceFlow
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset NormedSpace intervalIntegral JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveResourceL1 (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i,|x i|

theorem effective_resource_apply_l1 (A : EffectiveEucEnd I) (x : EuclideanSpace ℝ I)
    {P : ℝ} (hC : ∀ j,columnAbs (effectiveOperatorMatrix A) j≤P) :
    effectiveResourceL1 (A x)≤P*effectiveResourceL1 x := by
  unfold effectiveResourceL1
  calc
    _ = ∑ i, |∑ j, effectiveOperatorMatrix A i j*x j| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [eucOperator_expand]
      rfl
    _ ≤ ∑ i,∑ j,|effectiveOperatorMatrix A i j*x j| :=
      Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j,columnAbs (effectiveOperatorMatrix A) j*|x j| := by
      simp only [abs_mul]
      rw [Finset.sum_comm]
      simp only [columnAbs,Finset.sum_mul]
    _ ≤ P*∑ j,|x j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hC j) (abs_nonneg _))

set_option maxHeartbeats 2400000 in
omit [DecidableEq I] in
/-- Exact forced vector variation-of-constants with the existing constant
reference matrix; the mismatch `W-B` remains in the source, with its sign. -/
theorem effective_resource_forced_fixed_duhamel (B : EffectiveEucEnd I) (W : ℝ→EffectiveEucEnd I)
    (z f : ℝ→EuclideanSpace ℝ I) (hW : Continuous W) (hf : Continuous f)
    (hz : ∀ t,HasDerivAt z (f t-W t (z t)) t) (a b : ℝ) :
    z b = (exp ((a-b) • B)) (z a)+
      ∫ t in a..b,(exp ((t-b) • B)) (f t-(W t-B) (z t)) := by
  let F : ℝ→EffectiveEucEnd I := fun s=>exp ((s-b) • B)
  have hF (s : ℝ) : HasDerivAt F (F s*B) s := by
    simpa only [F,Function.comp_def,id_eq,one_smul] using
      (hasDerivAt_exp_smul_const (𝕂:=ℝ) B (s-b)).scomp s ((hasDerivAt_id s).sub_const b)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hF t).continuousAt)
  have hzc : Continuous z := continuous_iff_continuousAt.mpr (fun t=>(hz t).continuousAt)
  have hD (t : ℝ) : HasDerivAt (fun s=>F s (z s)) (F t (f t-(W t-B) (z t))) t := by
    convert (hF t).clm_apply (hz t) using 1
    simp only [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,
      sub_apply,map_sub]
    abel
  have hI : IntervalIntegrable (fun t=>F t (f t-(W t-B) (z t))) volume a b :=
    (hFc.clm_apply (hf.sub ((hW.sub continuous_const).clm_apply hzc))).intervalIntegrable a b
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t) hI
  have hEnd : F b=1 := by
    unfold F
    rw [sub_self,show (0:ℝ) • B=0 from zero_smul ℝ B, exp_zero]
  rw [hEnd,one_apply_eq_self] at H
  change z b=F a (z a)+ _
  rw [H]
  abel

#print axioms effective_resource_apply_l1
#print axioms effective_resource_forced_fixed_duhamel
end
end JSP960.TrueFourCycle

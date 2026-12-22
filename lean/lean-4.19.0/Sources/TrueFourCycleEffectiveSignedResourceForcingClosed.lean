module

public import TrueFourCycleEffectiveSignedResourceForcing
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset NormedSpace intervalIntegral JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Exact forced vector variation-of-constants with the existing constant
reference matrix; the mismatch `W-B` remains in the source, with its sign. -/
theorem effective_resource_forced_fixed_duhamel_closed (B : EffectiveEucEnd I) (W : ℝ→EffectiveEucEnd I)
    (z f : ℝ→EuclideanSpace ℝ I) (hW : Continuous W) (hf : Continuous f)
    (hzc : Continuous z) {a b : ℝ} (hab : a≤b)
    (hz : ∀ t∈Set.Ioo a b,HasDerivAt z (f t-W t (z t)) t) :
    z b = (exp ((a-b) • B)) (z a)+
      ∫ t in a..b,(exp ((t-b) • B)) (f t-(W t-B) (z t)) := by
  let F : ℝ→EffectiveEucEnd I := fun s=>exp ((s-b) • B)
  have hF (s : ℝ) : HasDerivAt F (F s*B) s := by
    simpa only [F,Function.comp_def,id_eq,one_smul] using
      (hasDerivAt_exp_smul_const (𝕂:=ℝ) B (s-b)).scomp s ((hasDerivAt_id s).sub_const b)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hF t).continuousAt)
  have hD (t : ℝ) (ht : t∈Set.Ioo a b) : HasDerivAt (fun s=>F s (z s)) (F t (f t-(W t-B) (z t))) t := by
    convert (hF t).clm_apply (hz t ht) using 1
    simp only [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,
      sub_apply,map_sub]
    abel
  have hI : IntervalIntegrable (fun t=>F t (f t-(W t-B) (z t))) volume a b :=
    (hFc.clm_apply (hf.sub ((hW.sub continuous_const).clm_apply hzc))).intervalIntegrable a b
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hFc.clm_apply hzc).continuousOn (fun t ht=>hD t ht) hI
  have hEnd : F b=1 := by
    unfold F
    rw [sub_self,show (0:ℝ) • B=0 from zero_smul ℝ B, exp_zero]
  rw [hEnd,one_apply_eq_self] at H
  change z b=F a (z a)+ _
  rw [H]
  abel

#print axioms effective_resource_forced_fixed_duhamel_closed
end
end JSP960.TrueFourCycle

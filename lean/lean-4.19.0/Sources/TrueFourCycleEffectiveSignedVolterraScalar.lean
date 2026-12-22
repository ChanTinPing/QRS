module

public import TrueFourCycleEffectiveDuplicateKernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

namespace JSP960.TrueFourCycle
open Real MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

/-- A fixed signed homogeneous resolvent contributes the constant P,
while the non-autonomous correction contributes only its small integrated norm. -/
theorem effective_signed_volterra_scalar (g : ℝ→ℝ) (hg : Continuous g)
    {a b P k : ℝ} (hab : a≤b) (hk : 0≤k)
    (h : ∀ t∈Set.Icc a b,g t≤P+k*(∫ u in a..t,g u)) :
    ∀ t∈Set.Icc a b,g t≤P*Real.exp (k*(t-a)) := by
  let G := fun t=>P+k*(∫ u in a..t,g u)
  let H := fun t=>G t*Real.exp (-k*(t-a))
  have hG (t : ℝ) : HasDerivAt G (k*g t) t := by
    exact ((hg.integral_hasStrictDerivAt a t).hasDerivAt.const_mul k).const_add P
  have hH (t : ℝ) : HasDerivAt H
      ((k*(g t-G t))*Real.exp (-k*(t-a))) t := by
    have hf : HasDerivAt (fun t=>Real.exp (-k*(t-a))) ((-k)*Real.exp (-k*(t-a))) t := by
      have hLinear : HasDerivAt (fun x : ℝ => -k*(x-a)) (-k) t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul (-k)
      exact mul_comm (Real.exp _) (-k) ▸ hLinear.exp
    convert (hG t).mul hf using 1; ring
  have hMon : AntitoneOn H (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact (continuous_iff_continuousAt.mpr (fun t=>(hH t).continuousAt)).continuousOn
    · exact fun t _=>(hH t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hH t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr (h t ht'))) (Real.exp_nonneg _)
  intro t ht
  have hA : H a=P := by simp [H,G]
  have hCmp := hMon ⟨le_rfl,hab⟩ ht ht.1
  rw [hA] at hCmp
  refine (h t ht).trans ?_
  have Hcmp := mul_le_mul_of_nonneg_right hCmp (Real.exp_nonneg (k*(t-a)))
  change (G t*Real.exp (-k*(t-a)))*Real.exp (k*(t-a))≤_ at Hcmp
  rw [mul_assoc,←Real.exp_add,show -k*(t-a)+k*(t-a)=0 by ring,Real.exp_zero,mul_one] at Hcmp
  exact Hcmp

#print axioms effective_signed_volterra_scalar
end
end JSP960.TrueFourCycle

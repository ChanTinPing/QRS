module

public import TrueFourCycleEffectiveSignedResourceForcing
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset NormedSpace intervalIntegral JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem effective_resource_l1_continuous (f : ℝ→EuclideanSpace ℝ I) (hf : Continuous f) :
    Continuous (fun t=>effectiveResourceL1 (f t)) := by
  unfold effectiveResourceL1
  exact continuous_finsetSum _ (fun i _=>(((PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).continuous).comp hf).abs)

omit [DecidableEq I] in
theorem effective_resource_l1_interval_integral (f : ℝ→EuclideanSpace ℝ I) (hf : Continuous f)
    {a b : ℝ} (hab : a≤b) :
    effectiveResourceL1 (∫ t in a..b,f t)≤∫ t in a..b,effectiveResourceL1 (f t) := by
  unfold effectiveResourceL1
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro j _
    change |(PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) j) (∫ t in a..b,f t)|≤_
    rw [←(PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) j).intervalIntegral_comp_comm (hf.intervalIntegrable a b)]
    simpa only [Real.norm_eq_abs,PiLp.proj_apply] using
      (intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
        (f:=fun t=>(PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) j) (f t)) hab)
  · intro j _
    exact ((((PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) j).continuous).comp hf).abs).intervalIntegrable a b

omit [DecidableEq I] in
theorem effective_resource_l1_add (x y : EuclideanSpace ℝ I) :
    effectiveResourceL1 (x+y)≤effectiveResourceL1 x+effectiveResourceL1 y := by
  unfold effectiveResourceL1
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>abs_add_le (x i) (y i))

omit [DecidableEq I] in
theorem effective_resource_l1_neg (x : EuclideanSpace ℝ I) :
    effectiveResourceL1 (-x)=effectiveResourceL1 x := by
  unfold effectiveResourceL1
  simp only [PiLp.neg_apply,abs_neg]

set_option maxHeartbeats 3100000 in
theorem effective_resource_forced_l1_bound (B : EffectiveEucEnd I) (W : ℝ→EffectiveEucEnd I)
    (z f : ℝ→EuclideanSpace ℝ I) (hW : Continuous W) (hf : Continuous f)
    (hz : ∀ t,HasDerivAt z (f t-W t (z t)) t) {a b P δ : ℝ}
    (hab : a≤b) (hP : 0≤P)
    (hKernel : ∀ t∈Set.Icc a b,∀ j,
      columnAbs (effectiveOperatorMatrix (exp ((t-b) • B))) j≤P)
    (hErr : ∀ t∈Set.Icc a b,∀ j,columnAbs (effectiveOperatorMatrix (W t-B)) j≤δ) :
    effectiveResourceL1 (z b) ≤ P*(effectiveResourceL1 (z a) +
       ∫ t in a..b,(effectiveResourceL1 (f t)+δ*effectiveResourceL1 (z t))) := by
  let F := fun t : ℝ=>exp ((t-b) • B)
  let H := fun t=>f t-(W t-B) (z t)
  let G := fun t=>F t (H t)
  let : NormedAlgebra ℚ (EffectiveEucEnd I) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hFc : Continuous F := exp_continuous.comp ((continuous_id.sub continuous_const).smul continuous_const)
  have hzc : Continuous z := continuous_iff_continuousAt.mpr (fun t=>(hz t).continuousAt)
  have hGc : Continuous G := hFc.clm_apply (hf.sub ((hW.sub continuous_const).clm_apply hzc))
  have hE := effective_resource_forced_fixed_duhamel B W z f hW hf hz a b
  change z b=F a (z a)+(∫ t in a..b,G t) at hE
  have hB (t : ℝ) (ht : t∈Set.Icc a b) : effectiveResourceL1 (G t)≤
      P*(effectiveResourceL1 (f t)+δ*effectiveResourceL1 (z t)) := by
    apply (effective_resource_apply_l1 (F t) (H t) (hKernel t ht)).trans
    apply mul_le_mul_of_nonneg_left _ hP
    have hSub : effectiveResourceL1 (H t)≤effectiveResourceL1 (f t)+effectiveResourceL1 ((W t-B) (z t)) := by
      simpa only [H,sub_eq_add_neg,effective_resource_l1_neg] using
        effective_resource_l1_add (f t) (-((W t-B) (z t)))
    exact hSub.trans (add_le_add_right (effective_resource_apply_l1 (W t-B) (z t) (hErr t ht)) _)
  rw [hE]
  refine (effective_resource_l1_add _ _).trans ?_
  refine (add_le_add (effective_resource_apply_l1 (F a) _ (hKernel a ⟨le_rfl,hab⟩))
    (effective_resource_l1_interval_integral G hGc hab)).trans ?_
  have hCont : Continuous (fun t=>P*(effectiveResourceL1 (f t)+δ*effectiveResourceL1 (z t))) :=
    continuous_const.mul ((effective_resource_l1_continuous f hf).add
      (continuous_const.mul (effective_resource_l1_continuous z hzc)))
  rw [mul_add,←intervalIntegral.integral_const_mul]
  exact add_le_add_right (intervalIntegral.integral_mono_on hab
    ((effective_resource_l1_continuous G hGc).intervalIntegrable a b)
    (hCont.intervalIntegrable a b) hB) _

#print axioms effective_resource_forced_l1_bound
end
end JSP960.TrueFourCycle

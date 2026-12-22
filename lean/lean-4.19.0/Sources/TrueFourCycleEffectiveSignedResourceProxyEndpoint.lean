module

public import TrueFourCycleEffectiveSignedResourceForcingClosed
public import TrueFourCycleEffectiveSignedResourceForcingBound
public import TrueFourCycleEffectiveSignedResourceProxyAbsorb
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset NormedSpace intervalIntegral JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 3100000 in
theorem effective_resource_forced_l1_bound_closed (B : EffectiveEucEnd I) (W : ℝ→EffectiveEucEnd I)
    (z f : ℝ→EuclideanSpace ℝ I) (hW : Continuous W) (hf : Continuous f)
    (hzc : Continuous z) {a b P δ : ℝ}
    (hab : a≤b) (hP : 0≤P) (hz : ∀ t∈Set.Ioo a b,HasDerivAt z (f t-W t (z t)) t)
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
  have hGc : Continuous G := hFc.clm_apply (hf.sub ((hW.sub continuous_const).clm_apply hzc))
  have hE := effective_resource_forced_fixed_duhamel_closed B W z f hW hf hzc hab hz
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


set_option maxHeartbeats 5800000 in
theorem effective_resource_forced_proxy_endpoint (F : EffectiveEucEnd I)
    (W : ℝ→EffectiveEucEnd I) (z f : ℝ→EuclideanSpace ℝ I)
    (hW : Continuous W) (hf : Continuous f) (hz : Continuous z) (h0 : z 0=0)
    {S P c d e A B δ : ℝ} (hS : 0≤S) (hP : 0≤P) (hc : 0≤c)
    (hd : 0≤d) (he : 0≤e) (hB : 0≤B) (hδ : 0≤δ) (heSmall : e≤1/2)
    (hSmall : P*(d+δ)+2*P*c*e≤1/2)
    (hDer : ∀ t∈Set.Ioo 0 S,HasDerivAt z (f t-W t (z t)) t)
    (hKernel : ∀ t∈Set.Icc 0 S,∀ j,columnAbs (effectiveOperatorMatrix (exp ((-t) • F))) j≤P)
    (hErr : ∀ t∈Set.Icc 0 S,∀ j,columnAbs (effectiveOperatorMatrix (W t-F)) j≤δ)
    (Y : ℝ→ℝ) (hY : Continuous Y) (hYp : ∀ u∈Set.Icc 0 S,0≤Y u)
    (hAux : ∀ u∈Set.Icc 0 S,Y u≤A*Real.exp u+
      e*∫ v in (0:ℝ)..u,effectiveResourceL1 (z v)+Y v)
    (hSource : ∀ u∈Set.Icc 0 S,effectiveResourceL1 (f u)≤
      B*Real.exp u+c*Y u+d*effectiveResourceL1 (z u)) :
    ∀ u∈Set.Icc 0 S,effectiveResourceL1 (z u)≤2*P*(B+2*c*A)*Real.exp u := by
  let X := fun u=>effectiveResourceL1 (z u)
  apply effective_resource_proxy_absorption hS hP hc (add_nonneg hd hδ) he hB heSmall hSmall
    (effective_resource_l1_continuous z hz)
    (hY:=hY) (hXp:=fun u _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) (hYp:=hYp) _ hAux
  intro u hu
  have hK (t : ℝ) (ht : t∈Set.Icc 0 u) (j : I) :
      columnAbs (effectiveOperatorMatrix (exp ((t-u) • F))) j≤P := by
    rw [show t-u= -(u-t) by ring]
    exact hKernel (u-t) ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hu.2⟩ j
  have H := effective_resource_forced_l1_bound_closed F W z f hW hf hz hu.1 hP
      (fun t ht=>hDer t ⟨ht.1,ht.2.trans_le hu.2⟩) hK
      (fun t ht=>hErr t ⟨ht.1,ht.2.trans hu.2⟩)
  rw [h0,show effectiveResourceL1 (0:EuclideanSpace ℝ I)=0 by simp [effectiveResourceL1],zero_add] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ hP
  have hX := effective_resource_l1_continuous z hz
  have hin : Continuous (fun t=>effectiveResourceL1 (f t)+δ*X t) :=
    (effective_resource_l1_continuous f hf).add (continuous_const.mul hX)
  have hout : Continuous (fun t=>B*Real.exp t+c*Y t+(d+δ)*X t) :=
    ((continuous_const.mul Real.continuous_exp).add (continuous_const.mul hY)).add (continuous_const.mul hX)
  apply intervalIntegral.integral_mono_on hu.1 (hin.intervalIntegrable 0 u) (hout.intervalIntegrable 0 u)
  intro t ht
  have Ht := hSource t ⟨ht.1,ht.2.trans hu.2⟩
  unfold X
  linarith only [Ht]

#print axioms effective_resource_forced_l1_bound_closed
#print axioms effective_resource_forced_proxy_endpoint
end
end JSP960.TrueFourCycle

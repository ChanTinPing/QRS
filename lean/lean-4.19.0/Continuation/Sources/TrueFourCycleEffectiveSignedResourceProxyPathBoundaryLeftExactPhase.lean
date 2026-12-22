module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundarySpokePacket
public import TrueFourCycleEffectiveSignedResourceProxyPathArmPhaseExact
public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateExactArms
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped Interval Classical
noncomputable section

set_option maxHeartbeats 6500000 in
/-- The left-empty terms really have one shared arrival mark. The
unmoved endpoint still contributes its original deadline s inside
the common-spoke covariance. It must not be clipped at the moving
arm's stopping mark. -/
theorem effective_proxy_left_empty_spoke_phase_exact {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    (hν : ∀ e,Continuous (offLifetimeTail (ν e)))
    {D U s : ℝ} (hD : 0<D) (hU : 0≤U)
    (ht : effectiveLinkPhysicalTime D U≤1) :
    let φ := effectiveLinkPhysicalTime D
    let t := φ U
    let W := fun (i : Fin p) x=>effectiveSpokeRightStep (show p≤p+1 by omega) ν i (φ x)*
      effectiveLinkPhaseRate D x
    (∫ z,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1)) ν s t z ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
      ∫ x in (0:ℝ)..U,
        effectivePathSpokeCov (ν (.inl 0)) (φ x) s*
          offLifetimeTail (ν (.inr 0)) (φ x)*
          (offLifetimeTail (ν (.inl (Fin.last (p+1)))) t*effectiveArmOrderedConvolution W x U)*
          effectiveLinkPhaseRate D x := by
  intro φ t W
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let w := effectiveSpokeRightStep (show p≤p+1 by omega) ν
  let m := ν (.inl 0)
  let r := ν (.inr 0)
  let b := offLifetimeTail (ν (.inl (Fin.last (p+1)))) t
  let A := fun a=>effectivePathSpokeCov m a s*offLifetimeTail r a*(b*effectiveUniformArmMass w a t)
  have hcut : t∈Icc (0:ℝ) 1 := ⟨effective_link_physical_time_nonneg hD hU,ht⟩
  have hExact : (∫ z,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1)) ν s t z ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
      ∫ a in (0:ℝ)..t,A a := by
    rw [effective_empty_left_spoke_conditional_integral (fun _=>clockMeasure) ν s t]
    unfold clockMeasure
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    calc
      _ = ∫ a in (0:ℝ)..1,if a<t then A a else 0 := by
        apply intervalIntegral.integral_congr
        intro a _
        have hArm := effective_spoke_ordinary_arm_mass
          (p:=0) (q:=p) (by omega) (by omega) ν s t a a
        dsimp only
        unfold clockMeasure at hArm
        rw [hArm.2]
        by_cases ha : a<t
        · simp only [effectiveLeftEmptySpokeCenter,ite_eq_left ha,A,w,m,r,b]
          have hSwap : effectivePathSpokeCov (ν (.inl 0)) s a =
              effectivePathSpokeCov (ν (.inl 0)) a s := by
            simp [effectivePathSpokeCov,max_comm,min_comm]
          rw [hSwap]
        · simp [effectiveLeftEmptySpokeCenter,ha]
      _ = _ := effective_proxy_tetra_strict_mark_clip A hcut
  let B := fun a=>effectivePathSpokeCov m a s*offLifetimeTail r a*(b*effectiveArmOrderedConvolution w a t)
  have hw (i : Fin p) : Continuous (w i) := by unfold w effectiveSpokeRightStep; exact (hν _).mul (hν _)
  have hAB : (∫ a in (0:ℝ)..t,A a)=∫ a in (0:ℝ)..t,B a := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le hcut.1] at ha
    unfold A B
    rw [effective_uniform_arm_eq_ordered_convolution w (fun i=>(hw i).measurable)
      (fun i z=>by
        have h := effective_proxy_right_step_unit (Nat.le_succ p) ν i z
        exact (abs_of_nonneg h.1).le.trans h.2) ha.1 ha.2 ht]
  have hC : Continuous (fun a=>effectivePathSpokeCov m a s) := by
    unfold effectivePathSpokeCov
    exact ((hν _).comp (continuous_id.max continuous_const)).mul
      (continuous_const.sub ((hν _).comp (continuous_id.min continuous_const)))
  have hB : Continuous B := (hC.mul (hν _)).mul (continuous_const.mul
    ((effective_arm_convolution_joint_continuous w hw).comp (continuous_id.prodMk continuous_const)))
  have hSub := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=U)
    (fun j _=>effective_link_physical_time_deriv D j hD)
    (effective_phase_rate_continuous D).continuousOn hB
  rw [effective_link_physical_time_zero D] at hSub
  rw [hExact,hAB,←hSub]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [B,t,W,φ,Function.comp_apply]
  rw [effective_proxy_arm_convolution_phase_exact hD w hw x U]
  rfl

#print axioms effective_proxy_left_empty_spoke_phase_exact
end
end JSP960.TrueFourCycle

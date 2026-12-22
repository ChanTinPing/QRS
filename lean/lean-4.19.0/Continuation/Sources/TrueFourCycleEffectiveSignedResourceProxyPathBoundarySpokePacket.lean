module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundarySpokePositive
public import TrueFourCycleEffectiveSignedResourceProxyTetraMarkClip
public import TrueFourCycleEffectiveSignedResourceProxyPathOpenSpokeMeasured
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity
open scoped Interval Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem effective_proxy_path_right_empty_positive {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (hU : 0≤U) (_hV : 0≤V) (hκ : 0≤κ)
    (ht : effectiveLinkPhysicalTime D U≤1) (_hs : effectiveLinkPhysicalTime D V≤1)
    (hQ : ∀ e,∀ t∈Icc (0:ℝ) 1,offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    |∫ w,effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1)) ν t s w ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)| ≤
      ∫ x in (0:ℝ)..U,
        (offLifetimeTail (ν (.inl 0)) t*offLifetimeTail (ν (.inl (Fin.last (p+1)))) s)*
        ((κ^2)^p*κ/D^(p+1))*(Real.exp x*((U-x)^p/(p.factorial:ℝ))) := by
  intro t s
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hφ0 (x : ℝ) (hx : 0≤x) : 0≤effectiveLinkPhysicalTime D x := by
    unfold effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))) (by positivity)
  have hcut : t∈Icc (0:ℝ) 1 := ⟨hφ0 _ hU,ht⟩
  let w := effectiveSpokeLeftStep (show p≤p+1 by omega) ν
  let A := fun a=>effectivePathSpokeCov (ν (.inl (Fin.last (p+1)))) a s*
    offLifetimeTail (ν (.inr (Fin.last p))) a*(offLifetimeTail (ν (.inl 0)) t*
      effectiveUniformArmMass w a t)
  have hExact : (∫ z,effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1)) ν t s z ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
      ∫ a in (0:ℝ)..t,A a := by
    rw [effective_empty_right_spoke_conditional_integral (fun _=>clockMeasure) ν t s]
    unfold clockMeasure
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    calc
      _ = ∫ a in (0:ℝ)..1,if a<t then A a else 0 := by
        apply intervalIntegral.integral_congr
        intro a _
        have hArm := effective_spoke_ordinary_arm_mass
          (p:=p) (q:=0) (by omega) (by omega) ν t s a a
        dsimp only
        unfold clockMeasure at hArm
        rw [hArm.1]
        by_cases ha : a<t
        · simp only [effectiveRightEmptySpokeCenter,ite_eq_left ha,A,w]
        · simp [effectiveRightEmptySpokeCenter,ha]
      _ = _ := effective_proxy_tetra_strict_mark_clip A hcut
  rw [hExact]
  exact effective_proxy_boundary_spoke_positive (ν (.inl (Fin.last (p+1)))) (ν (.inr (Fin.last p))) w
    (fun _=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _))
    (effective_proxy_left_step_unit (by omega) ν)
    hD hU hκ (effective_lifetime_tail_bounds (ν (.inl 0)) t) ht
    (fun a ha=>hQ _ a ⟨ha.1,ha.2.trans ht⟩)
    (fun _ a ha=>effective_proxy_life_two_step_majorant _ _
      (hQ _ a ⟨ha.1,ha.2.trans ht⟩)
      (hQ _ a ⟨ha.1,ha.2.trans ht⟩))

#print axioms effective_proxy_path_right_empty_positive

set_option maxHeartbeats 4000000 in
theorem effective_proxy_path_left_empty_positive {p : ℕ}
    (ν : EffectivePathLifeKey (p+1)→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D U V κ : ℝ} (hD : 0<D) (_hU : 0≤U) (hV : 0≤V) (hκ : 0≤κ)
    (_ht : effectiveLinkPhysicalTime D U≤1) (hs : effectiveLinkPhysicalTime D V≤1)
    (hQ : ∀ e,∀ t∈Icc (0:ℝ) 1,offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    |∫ w,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1)) ν t s w ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)| ≤
      ∫ x in (0:ℝ)..V,
        (offLifetimeTail (ν (.inl (Fin.last (p+1)))) s*offLifetimeTail (ν (.inl 0)) t)*
        ((κ^2)^p*κ/D^(p+1))*(Real.exp x*((V-x)^p/(p.factorial:ℝ))) := by
  intro t s
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hφ0 (x : ℝ) (hx : 0≤x) : 0≤effectiveLinkPhysicalTime D x := by
    unfold effectiveLinkPhysicalTime
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))) (by positivity)
  have hcut : s∈Icc (0:ℝ) 1 := ⟨hφ0 _ hV,hs⟩
  let w := effectiveSpokeRightStep (show p≤p+1 by omega) ν
  let A := fun a=>effectivePathSpokeCov (ν (.inl 0)) a t*
    offLifetimeTail (ν (.inr 0)) a*(offLifetimeTail (ν (.inl (Fin.last (p+1)))) s*
      effectiveUniformArmMass w a s)
  have hExact : (∫ z,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1)) ν t s z ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
      ∫ a in (0:ℝ)..s,A a := by
    rw [effective_empty_left_spoke_conditional_integral (fun _=>clockMeasure) ν t s]
    unfold clockMeasure
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    calc
      _ = ∫ a in (0:ℝ)..1,if a<s then A a else 0 := by
        apply intervalIntegral.integral_congr
        intro a _
        have hArm := effective_spoke_ordinary_arm_mass
          (p:=0) (q:=p) (by omega) (by omega) ν t s a a
        dsimp only
        unfold clockMeasure at hArm
        rw [hArm.2]
        by_cases ha : a<s
        · simp only [effectiveLeftEmptySpokeCenter,ite_eq_left ha,A,w]
          have hm : effectivePathSpokeCov (ν (.inl 0)) t a =
              effectivePathSpokeCov (ν (.inl 0)) a t := by
            simp [effectivePathSpokeCov,max_comm,min_comm]
          rw [hm]
        · simp [effectiveLeftEmptySpokeCenter,ha]
      _ = _ := effective_proxy_tetra_strict_mark_clip A hcut
  rw [hExact]
  exact effective_proxy_boundary_spoke_positive (ν (.inl 0)) (ν (.inr 0)) w
    (fun _=>(effective_offLifetimeTail_measurable _).mul (effective_offLifetimeTail_measurable _))
    (effective_proxy_right_step_unit (by omega) ν)
    hD hV hκ (effective_lifetime_tail_bounds (ν (.inl (Fin.last (p+1)))) s) hs
    (fun a ha=>hQ _ a ⟨ha.1,ha.2.trans hs⟩)
    (fun _ a ha=>effective_proxy_life_two_step_majorant _ _
      (hQ _ a ⟨ha.1,ha.2.trans hs⟩)
      (hQ _ a ⟨ha.1,ha.2.trans hs⟩))

#print axioms effective_proxy_path_left_empty_positive
end
end JSP960.TrueFourCycle

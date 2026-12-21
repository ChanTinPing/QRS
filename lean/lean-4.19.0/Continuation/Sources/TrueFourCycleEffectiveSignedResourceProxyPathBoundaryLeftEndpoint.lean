module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryLeftWordEquiv
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveJointWalk
public import TrueFourCycleEffectiveUnrestrictedMeetingSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory JSP960.BookPrivateCavity
open scoped BigOperators Classical Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 8000000 in
/-- One boundary clock, one occupied-endpoint rim. The diagonal
weight is the *un-normalized* covariance at the empty endpoint;
it remains inside the matrix until choosing a positive envelope. -/
theorem effective_proxy_left_empty_endpoint_matrix
    (p : ℕ) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (hm : ∀ i,Continuous (offLifetimeTail (m i))) (hr : ∀ i j,Continuous (offLifetimeTail (r i j)))
    (u v : I) {D U s : ℝ} (hD : 0<D) (hU : 0≤U)
    (ht : effectiveLinkPhysicalTime D U≤1) :
    let φ := effectiveLinkPhysicalTime D
    let t := φ U
    let d := effectiveLinkPhaseRate D
    let W := fun z x y=>d z*effectiveLifetimeTransition m r (φ z) x y
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    let H : ℝ → Matrix I I ℝ := fun z x y=>d z*offLifetimeTail (r x y) (φ z)*effectivePathSpokeCov (m y) (φ z) s
    (∑ P : {P : Fin (p+2)→I // P 0=u ∧ P (Fin.last (p+1))=v},
      ∫ z,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1))
        (effectiveLabelPathLifetimes P.val m r) s t z ∂
            Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
      offLifetimeTail (m v) t * ∫ z in (0:ℝ)..U,
        (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z) v u := by
  intro φ t d W F H
  let G := fun P : {P : Fin (p+2)→I // P 0=u ∧ P (Fin.last (p+1))=v}=>
    ∫ z,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1))
      (effectiveLabelPathLifetimes P.val m r) s t z ∂
        Measure.pi (fun _ : Fin (p+1)=>clockMeasure)
  let e := effectiveProxyLeftEmptyWordsEquiv p u v
  let K := fun (x : Fin p→I) z=>effectiveArmOrderedConvolution (effectiveWalkStep W v x) z U*
    H z (effectiveWalkTarget v x) u
  have hφ : Continuous φ := by unfold φ effectiveLinkPhysicalTime; fun_prop
  have hW : Continuous W := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (effective_phase_rate_continuous D).mul
      (((hm j).comp hφ).mul ((hr i j).comp hφ))
  have hH (i j : I) : Continuous (fun z=>H z i j) := by
    have hCov : Continuous (fun z=>effectivePathSpokeCov (m j) (φ z) s) := by
      unfold effectivePathSpokeCov
      exact ((hm j).comp (hφ.max continuous_const)).mul
        (continuous_const.sub ((hm j).comp (hφ.min continuous_const)))
    exact ((effective_phase_rate_continuous D).mul ((hr i j).comp hφ)).mul hCov
  have hOne (x : Fin p→I) : G (e x)=offLifetimeTail (m v) t*∫ z in (0:ℝ)..U,K x z := by
    let P := (e x).val
    let ν := effectiveLabelPathLifetimes P m r
    let hk : p≤p+1 := Nat.le_succ p
    have hν (i : EffectivePathLifeKey (p+1)) : Continuous (offLifetimeTail (ν i)) := by
      rcases i with i|i
      · exact hm _
      · exact hr _ _
    have hS : (fun i z=>effectiveSpokeRightStep hk ν i (φ z)*d z)=effectiveWalkStep W v x := by
      funext i z
      let j := (i.castLE hk).rev
      rw [effective_proxy_label_right_step_reverse hk P m r hSym]
      have h₀ : j.succ.rev=i.castSucc.castSucc := by
        apply Fin.ext
        simp only [j,Fin.val_rev,Fin.val_succ,Fin.coe_castLE,Fin.coe_castSucc]
        have := i.isLt
        omega
      have h₁ : j.castSucc.rev=i.succ.castSucc := by
        apply Fin.ext
        simp only [j,Fin.val_rev,Fin.val_succ,Fin.coe_castLE,Fin.coe_castSucc]
        have := i.isLt
        omega
      change effectiveLifetimeTransition m r (φ z)
        (effectiveProxyRightEmptyAssemble v u x j.succ.rev)
        (effectiveProxyRightEmptyAssemble v u x j.castSucc.rev)*d z=_
      unfold effectiveProxyRightEmptyAssemble effectiveWalkStep W
      rw [h₀,h₁,Fin.snoc_castSucc,Fin.snoc_castSucc,effectiveConsVertex_succ]
      exact mul_comm _ (d z)
    change (∫ z,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1)) ν s t z ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure))=_
    rw [effective_proxy_left_empty_spoke_phase_exact ν hν hD hU ht,
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    have h0 : P 0=u := (e x).2.1
    have hV : P (Fin.last (p+1))=v := (e x).2.2
    obtain ⟨hl,hr⟩ := effective_proxy_boundary_reversed_last_rim u v x
    change effectivePathSpokeCov (m (P 0)) (φ z) s *
      offLifetimeTail (r (P (0:Fin (p+1)).castSucc) (P (0:Fin (p+1)).succ)) (φ z) *
      (offLifetimeTail (m (P (Fin.last (p+1)))) t*effectiveArmOrderedConvolution
        (fun i=>fun a=>effectiveSpokeRightStep hk ν i (φ a)*d a) z U)*d z =
      offLifetimeTail (m v) t*K x z
    rw [h0,hV,hS,show P (0:Fin (p+1)).castSucc=u from hr,
      show P (0:Fin (p+1)).succ=effectiveWalkTarget v x from hl,hSym u (effectiveWalkTarget v x)]
    unfold K H
    ring
  have hI (x : Fin p→I) : IntervalIntegrable (K x) volume 0 U := by
    have hx := (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW v x)).comp
      (continuous_id.prodMk (continuous_const (y:=U)))
    exact (hx.mul (hH (effectiveWalkTarget v x) u)).intervalIntegrable _ _
  change (∑ P,G P)=_
  rw [←e.sum_comp G]
  simp_rw [hOne]
  rw [←Finset.mul_sum,←intervalIntegral.integral_finset_sum (fun x _=>hI x)]
  refine congrArg (fun z=>offLifetimeTail (m v) t*z) ?_
  apply intervalIntegral.integral_congr
  intro z _
  let E := fun z=>effectiveMatrixCLM (I:=I) (W z)
  have hE : Continuous E := effective_matrix_clm_continuous.comp hW
  have hChart (z : ℝ) : effectiveOperatorMatrix (E z)=W z := effective_operator_matrix_clm _
  change (∑ x,K x z)=(effectiveOperatorMatrix
    (orderedLinkDyson false z (fun s=>-E s) (fun _=>1) p U)*H z) v u
  rw [effective_proxy_walk_is_positive_dyson W hW E hE hChart,Matrix.mul_apply]
  unfold effectiveUnrestrictedArm
  rw [effective_endpoint_bucketed_sum (fun x=>effectiveWalkTarget v x)
    (fun x=>effectiveArmOrderedConvolution (effectiveWalkStep W v x) z U)
    (fun i=>H z i u)]

#print axioms effective_proxy_left_empty_endpoint_matrix
end
end JSP960.TrueFourCycle

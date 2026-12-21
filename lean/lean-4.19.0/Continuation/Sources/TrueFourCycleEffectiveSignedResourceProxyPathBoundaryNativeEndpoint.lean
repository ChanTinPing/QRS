module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryMeasuredIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Classical Interval
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 8000000 in
/-- One boundary clock, one occupied-endpoint rim. The diagonal
weight is the *un-normalized* covariance at the empty endpoint;
it remains inside the matrix until choosing a positive envelope. -/
private theorem effective_proxy_right_empty_endpoint_matrix
    (p : ℕ) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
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
      ∫ z,effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1))
        (effectiveLabelPathLifetimes P.val m r) t s z ∂
            Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
      offLifetimeTail (m u) t * ∫ z in (0:ℝ)..U,
        (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z) u v := by
  intro φ t d W F H
  let G := fun P : {P : Fin (p+2)→I // P 0=u ∧ P (Fin.last (p+1))=v}=>
    ∫ z,effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1))
      (effectiveLabelPathLifetimes P.val m r) t s z ∂
        Measure.pi (fun _ : Fin (p+1)=>clockMeasure)
  let e := effectiveProxyRightEmptyWordsEquiv p u v
  let K := fun (x : Fin p→I) z=>effectiveArmOrderedConvolution (effectiveWalkStep W u x) z U*
    H z (effectiveWalkTarget u x) v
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
  have hOne (x : Fin p→I) : G (e x)=offLifetimeTail (m u) t*∫ z in (0:ℝ)..U,K x z := by
    let P := (e x).val
    let ν := effectiveLabelPathLifetimes P m r
    let hk : p≤p+1 := Nat.le_succ p
    have hν (i : EffectivePathLifeKey (p+1)) : Continuous (offLifetimeTail (ν i)) := by
      rcases i with i|i
      · exact hm _
      · exact hr _ _
    have hS : (fun i z=>effectiveSpokeLeftStep hk ν i (φ z)*d z)=effectiveWalkStep W u x := by
      funext i z
      change effectiveLifetimeTransition m r (φ z)
        (effectiveProxyRightEmptyAssemble u v x i.castSucc.castSucc)
        (effectiveProxyRightEmptyAssemble u v x i.succ.castSucc)*d z=_
      unfold effectiveProxyRightEmptyAssemble effectiveWalkStep W
      rw [Fin.snoc_castSucc,Fin.snoc_castSucc,effectiveConsVertex_succ]
      exact mul_comm _ (d z)
    change (∫ z,effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1)) ν t s z ∂
      Measure.pi (fun _ : Fin (p+1)=>clockMeasure))=_
    rw [effective_proxy_right_empty_spoke_phase_exact ν hν hD hU ht,
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    have h0 : P 0=u := (e x).2.1
    have hV : P (Fin.last (p+1))=v := (e x).2.2
    obtain ⟨hl,hr⟩ := effective_proxy_right_empty_last_rim u v x
    change effectivePathSpokeCov (m (P (Fin.last (p+1)))) (φ z) s *
      offLifetimeTail (r (P (Fin.last p).castSucc) (P (Fin.last p).succ)) (φ z) *
      (offLifetimeTail (m (P 0)) t*effectiveArmOrderedConvolution
        (fun i=>fun a=>effectiveSpokeLeftStep hk ν i (φ a)*d a) z U)*d z =
      offLifetimeTail (m u) t*K x z
    rw [h0,hV,hS,show P (Fin.last p).castSucc=effectiveWalkTarget u x from hl,
      show P (Fin.last p).succ=v from hr]
    unfold K H
    ring
  have hI (x : Fin p→I) : IntervalIntegrable (K x) volume 0 U := by
    have hx := (effective_arm_convolution_joint_continuous _ (effective_arm_walk_step_continuous W hW u x)).comp
      (continuous_id.prodMk (continuous_const (y:=U)))
    exact (hx.mul (hH (effectiveWalkTarget u x) v)).intervalIntegrable _ _
  change (∑ P,G P)=_
  rw [←e.sum_comp G]
  simp_rw [hOne]
  rw [←Finset.mul_sum,←intervalIntegral.integral_finset_sum (fun x _=>hI x)]
  refine congrArg (fun z=>offLifetimeTail (m u) t*z) ?_
  apply intervalIntegral.integral_congr
  intro z _
  let E := fun z=>effectiveMatrixCLM (I:=I) (W z)
  have hE : Continuous E := effective_matrix_clm_continuous.comp hW
  have hChart (z : ℝ) : effectiveOperatorMatrix (E z)=W z := effective_operator_matrix_clm _
  change (∑ x,K x z)=(effectiveOperatorMatrix
    (orderedLinkDyson false z (fun s=>-E s) (fun _=>1) p U)*H z) u v
  rw [effective_proxy_walk_is_positive_dyson W hW E hE hChart,Matrix.mul_apply]
  unfold effectiveUnrestrictedArm
  rw [effective_endpoint_bucketed_sum (fun x=>effectiveWalkTarget u x)
    (fun x=>effectiveArmOrderedConvolution (effectiveWalkStep W u x) z U)
    (fun i=>H z i v)]

set_option maxHeartbeats 7500000 in
theorem effective_proxy_boundary_native_endpoints
    (g : Graph) (v : GraphVertex g) {D S U V : ℝ}
    (hD : 0<D) (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z)
    (hPos : ∀ e z,z∈Icc 0 S→0<offLifetimeTail (law e) (effectiveLinkPhysicalTime D z))
    (p : ℕ) (a b : effectivePhysicalSpoke g v) :
    let I := effectivePhysicalSpoke g v
    let m := fun x : I=>law x.val
    let r := effectiveProxyFullRimLaw g v law
    let φ := effectiveLinkPhysicalTime D
    let t := φ U
    let s := φ V
    let W := fun z=>effectiveWeightedLink (effectivePhysicalLink g v D)
      (effectivePhysicalArrivalRatio g v θ z) (effectivePhysicalRimRatio g v θ z)
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    let R := effectiveNativeRimMatrix g v D θ
    let P := {P : Fin (p+2)→I // P 0=a ∧ P (Fin.last (p+1))=b}
    let μ := Measure.pi (fun _ : Fin (p+1)=>clockMeasure)
    (∑ A : P,∫ z,effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1))
      (effectiveLabelPathLifetimes A.val m r) t s z ∂μ) =
      offLifetimeTail (m a) t*(∫ z in (0:ℝ)..U,
        (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*
          effectiveProxyBoundaryNormalizedCentre R m φ s z) a b)*offLifetimeTail (m b) s ∧
    (∑ A : P,∫ z,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1))
      (effectiveLabelPathLifetimes A.val m r) t s z ∂μ) =
      offLifetimeTail (m b) s*(∫ z in (0:ℝ)..V,
        (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p V)*
          effectiveProxyBoundaryNormalizedCentre R m φ t z) b a)*offLifetimeTail (m a) t := by
  intro I m r φ t s W F R P μ
  have hW (z : ℝ) (hz : z∈Icc 0 S) :
      effectiveLinkPhaseRate D z • effectiveLifetimeTransition m r (φ z)=W z := by
    apply effective_native_port_ordinary_generator g v hD z θ m r
    · exact fun x=>hTail x.val z hz
    · intro x y
      exact (effective_proxy_full_rim_law_physical g v law x y (hPhys z hz).1).trans
        (effective_proxy_rim_field_phase g v hD _ θ z (fun e=>hTail e z hz) x y)
  have hR (z : ℝ) (hz : z∈Icc 0 S) :
      effectiveLinkPhaseRate D z • effectiveLifetimeCentral r (φ z)=Real.exp z • R z := by
    have h := (effective_proxy_measured_positive_mark_data g v hD law θ hPhys hTail).2 z hz
    rw [effective_physical_clock_clip_eq (hPhys z hz)] at h
    exact h
  have hm (x : I) : Continuous (offLifetimeTail (m x)) := hLaw x.val
  have hr (x y : I) : Continuous (offLifetimeTail (r x y)) :=
    effective_proxy_full_rim_law_continuous g v law hLaw x y
  constructor
  · rw [effective_proxy_right_empty_endpoint_matrix p m r hm hr a b hD hU.1 (hPhys U hU).2]
    rw [effective_proxy_boundary_measured_integral_rebase m r W R hU
      (fun j=>hPos j.val V hV) hW hR p a b]
    ring
  · rw [effective_proxy_left_empty_endpoint_matrix p m r
      (effective_proxy_full_rim_law_symmetric g v law) hm hr a b hD hV.1 (hPhys V hV).2]
    rw [effective_proxy_boundary_measured_integral_rebase m r W R hV
      (fun j=>hPos j.val U hU) hW hR p b a]
    ring

#print axioms effective_proxy_boundary_native_endpoints
end
end JSP960.TrueFourCycle

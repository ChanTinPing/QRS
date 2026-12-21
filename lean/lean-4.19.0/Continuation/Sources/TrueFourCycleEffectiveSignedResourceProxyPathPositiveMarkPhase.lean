module

public import TrueFourCycleEffectiveSignedPrefixLocalField
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveMarkWalk
public import TrueFourCycleEffectiveSignedResourceProxyPathOneClockMatrixPhase
public import TrueFourCycleEffectiveSignedPrefixNativePortChart
public import TrueFourCycleAdjacentOpenPhysicalClip
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set
open scoped BigOperators Interval Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 6500000 in
theorem effective_proxy_joint_mark_positive_phase_term {L : ℕ} (j : Fin L)
    (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i k,IsProbabilityMeasure (r i k)]
    (hSym : ∀ i k,r i k=r k i)
    (hM : ∀ i,ContinuousOn (offLifetimeTail (m i)) (Icc (0:ℝ) 1))
    (hR : ∀ i k,ContinuousOn (offLifetimeTail (r i k)) (Icc (0:ℝ) 1))
    (u v : I) {D S U V : ℝ} (hD : 0<D)
    (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (W : ℝ→EffectiveEucEnd I) (H : ℝ→Matrix I I ℝ)
    (hW : ∀ z∈Icc 0 S,effectiveLinkPhaseRate D z •
      effectiveMatrixCLM (I:=I)
        (effectiveLifetimeTransition m r (effectivePhysicalClockClip (effectiveLinkPhysicalTime D z)))=W z)
    (hH : ∀ x∈Icc 0 S,effectiveLinkPhaseRate D x •
       effectiveLifetimeCentral r (effectivePhysicalClockClip (effectiveLinkPhysicalTime D x))=H x) :
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    (∑ p : {P : Fin (L+1)→I // P 0=u ∧ P (Fin.last L)=v},
      effectiveFixedSharedJoint j p.1 m r t s) =
    (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      ∫ x in (0:ℝ)..min U V,
        (effectiveOperatorMatrix (orderedLinkDyson false x (fun w=>-W w) (fun _=>1) j.val U) *
          H x *
          (effectiveOperatorMatrix (orderedLinkDyson false x (fun w=>-W w) (fun _=>1) j.rev.val V))ᵀ) u v := by
  intro t s
  let clip := effectivePhysicalClockClip
  let φ := effectiveLinkPhysicalTime D
  let F := fun z=> -(effectiveMatrixCLM (I:=I) (effectiveLifetimeTransition m r (clip z)))
  let C := fun z=>effectiveLifetimeCentral r (clip z)
  have hMat : Continuous (fun z=>effectiveLifetimeTransition m r (clip z)) :=
    continuous_pi (fun i=>continuous_pi (fun k=>
      (effective_physical_comp_clamp_continuous _ (hM k)).mul
        (effective_physical_comp_clamp_continuous _ (hR i k))))
  have hF : Continuous F := (effective_matrix_clm_continuous.comp hMat).neg
  have hC : Continuous C :=
    continuous_pi (fun i=>continuous_pi (fun k=>effective_physical_comp_clamp_continuous _ (hR i k)))
  let f := fun z=>(effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) j.val t) *
    C z * (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) j.rev.val s))ᵀ) u v
  rw [effective_shared_factor_fixed_total_positive_clipped j m r hSym hM hR t s
    (hPhys U hU).2 (hPhys V hV).2 u v]
  change _*(∫ z,if z<t ∧ z<s then f z else 0 ∂effectiveClock)=_
  have hMin : min t s=φ (min U V) := by
    have hm := effective_link_physical_time_mono hD
    rcases le_total U V with h | h
    · rw [min_eq_left h,min_eq_left (hm h)]
    · rw [min_eq_right h,min_eq_right (hm h)]
  rw [adjacent_open_one_clock_exact_interval (hPhys U hU) (hPhys V hV) f,hMin]
  unfold f
  rw [effective_one_clock_matrix_phase false false F F C hF hF hC
    j.val j.rev.val u v (U:=U) (V:=V) hD]
  refine congrArg (fun val=>(offLifetimeTail (m u) t*offLifetimeTail (m v) s)*val) ?_
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (le_min hU.1 hV.1)] at hx
  have hxU : x≤U := hx.2.trans (min_le_left _ _)
  have hxV : x≤V := hx.2.trans (min_le_right _ _)
  let E := fun a=>effectiveLinkPhaseRate D a • F (φ a)
  have hNeg (a : ℝ) (ha : a∈Icc 0 S) : E a= -W a := by
    unfold E F
    rw [smul_neg,hW a ha]
  have hX := effective_dyson_local_field_congr false E (fun a=>-W a)
    (fun _=>1) (fun _=>1) x U hxU
    (fun a ha=>hNeg a ⟨hx.1.trans ha.1,ha.2.trans hU.2⟩) (fun _ _=>rfl) j.val
  have hY := effective_dyson_local_field_congr false E (fun a=>-W a)
    (fun _=>1) (fun _=>1) x V hxV
    (fun a ha=>hNeg a ⟨hx.1.trans ha.1,ha.2.trans hV.2⟩) (fun _ _=>rfl) j.rev.val
  change (effectiveOperatorMatrix (orderedLinkDyson false x E (fun _=>1) j.val U) *
    (effectiveLinkPhaseRate D x • C (φ x)) *
    (effectiveOperatorMatrix (orderedLinkDyson false x E (fun _=>1) j.rev.val V))ᵀ) u v=_
  rw [hX,hY]
  exact congrArg (fun A=> (effectiveOperatorMatrix (orderedLinkDyson false x (fun a=>-W a) (fun _=>1) j.val U)
      *A*(effectiveOperatorMatrix (orderedLinkDyson false x (fun a=>-W a) (fun _=>1) j.rev.val V))ᵀ) u v)
    (hH x ⟨hx.1,hxU.trans hU.2⟩)

#print axioms effective_proxy_joint_mark_positive_phase_term
end
end JSP960.TrueFourCycle

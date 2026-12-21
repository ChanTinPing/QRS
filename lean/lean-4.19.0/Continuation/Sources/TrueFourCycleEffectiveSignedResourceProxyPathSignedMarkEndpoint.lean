module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedMarkPhase
public import TrueFourCycleEffectiveSignedResourceProxyPathOneClockEntryIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Finset Set
open scoped BigOperators Interval Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_proxy_signed_mark_endpoint_entry {L : ℕ} (j : Fin L)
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
      (-1:ℝ)^(L+1)*effectiveFixedSharedJoint j p.1 m r t s) =
    (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      effectiveEntryIntegral (volume.restrict (Icc 0 (min U V))) (fun x=>
        effectiveOperatorMatrix (orderedLinkDyson false x W (fun _=>1) j.val U) *
          H x *
          (effectiveOperatorMatrix (orderedLinkDyson false x W (fun _=>1) j.rev.val V))ᵀ) u v := by
  intro t s
  rw [effective_proxy_joint_mark_signed_phase_term j m r hSym hM hR u v hD hU hV hPhys W H hW hH]
  refine congrArg (fun z=>(offLifetimeTail (m u) t*offLifetimeTail (m v) s)*z) ?_
  apply effective_one_clock_entry_integral _ hU.1 hV.1

#print axioms effective_proxy_signed_mark_endpoint_entry
end
end JSP960.TrueFourCycle

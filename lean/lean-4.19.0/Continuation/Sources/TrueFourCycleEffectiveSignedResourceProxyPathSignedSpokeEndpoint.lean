module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSpokePhase
public import TrueFourCycleEffectiveSignedResourceProxyPathSpokeWordSum
public import TrueFourCycleEffectiveSignedResourceProxyPathTwoClockEntryIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory Set Matrix
open scoped BigOperators Interval Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 5000000 in
theorem effective_proxy_signed_spoke_endpoint_entry
    (p q : ℕ) (m : I→Measure ℝ) (r : I→I→Measure ℝ)
    [∀ i,IsProbabilityMeasure (m i)] [∀ i j,IsProbabilityMeasure (r i j)]
    (hSym : ∀ i j,r i j=r j i)
    (hM : ∀ i,Continuous (offLifetimeTail (m i)))
    (hR : ∀ i j,Continuous (offLifetimeTail (r i j)))
    (u v : I) {D S U V : ℝ} (hD : 0<D)
    (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (W : ℝ→EffectiveEucEnd I) (H : ℝ×ℝ→Matrix I I ℝ)
    (hWc : Continuous W) (hHc : Continuous H)
    (hW : ∀ z∈Icc 0 S,effectiveLinkPhaseRate D z •
      effectiveMatrixCLM (I:=I)
        (effectiveLifetimeTransition m r (effectivePhysicalClockClip (effectiveLinkPhysicalTime D z)))=W z)
    (hH : ∀ x∈Icc 0 S,∀ y∈Icc 0 S,
      (effectiveLinkPhaseRate D x*effectiveLinkPhaseRate D y) •
        effectiveSpokeCentralMatrix m r
          (effectivePhysicalClockClip (effectiveLinkPhysicalTime D x))
          (effectivePhysicalClockClip (effectiveLinkPhysicalTime D y))=H (x,y)) :
    let L := EffectiveSpokePathLength p q
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    (∑ P : {P : Fin (L+1)→I // P 0=u ∧ P (Fin.last L)=v},
      (-1:ℝ)^L * ∫ marks,
      effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
        (effectiveLabelPathLifetimes P.val m r) t s marks
          ∂Measure.pi (fun _ : Fin L=>effectiveClock)) =
    (offLifetimeTail (m u) t*offLifetimeTail (m v) s) *
      effectiveEntryIntegral (volume.restrict (Icc 0 U ×ˢ Icc 0 V)) (fun z=>
        effectiveOperatorMatrix (orderedLinkDyson false z.1 W (fun _=>1) p U) *
        H z * (effectiveOperatorMatrix (orderedLinkDyson false z.2 W (fun _=>1) q V))ᵀ) u v := by
  intro L t s
  refine (effective_proxy_spoke_word_sum p q u v (fun P=>
    (-1:ℝ)^L * ∫ marks,
      effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
        (effectiveLabelPathLifetimes P m r) t s marks
          ∂Measure.pi (fun _ : Fin L=>effectiveClock))).trans ?_
  dsimp only [L,t,s]
  rw [effective_proxy_joint_spoke_signed_phase_term p q m r hSym hM hR u v
      hD hU hV hPhys W H hW hH]
  refine congrArg (fun z=>(offLifetimeTail (m u) t*offLifetimeTail (m v) s)*z) ?_
  let A := fun z : ℝ×ℝ=>effectiveOperatorMatrix (orderedLinkDyson false z.1 W (fun _=>1) p U)
  let B := fun z : ℝ×ℝ=>effectiveOperatorMatrix (orderedLinkDyson false z.2 W (fun _=>1) q V)
  have hA : Continuous A := effective_operator_matrix_continuous.comp
    ((effective_ordered_dyson_joint_continuous false W _ hWc continuous_const p).comp
      (continuous_fst.prodMk continuous_const))
  have hB : Continuous B := effective_operator_matrix_continuous.comp
    ((effective_ordered_dyson_joint_continuous false W _ hWc continuous_const q).comp
      (continuous_snd.prodMk continuous_const))
  have hT : Continuous (fun M : Matrix I I ℝ=>Mᵀ) :=
    continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  exact effective_two_clock_entry_integral (fun z=>A z*H z*(B z)ᵀ)
    ((hA.mul hHc).mul (hT.comp hB)) hU.1 hV.1 u v

#print axioms effective_proxy_signed_spoke_endpoint_entry
end
end JSP960.TrueFourCycle

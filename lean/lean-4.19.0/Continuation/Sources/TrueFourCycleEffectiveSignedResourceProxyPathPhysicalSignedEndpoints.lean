module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSpokeEndpoint
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedMarkEndpoint
public import TrueFourCycleEffectiveSignedResourceProxyPathMeasuredSignedSpoke
public import TrueFourCycleEffectiveSignedResourceProxyPathMeasuredPositiveMark
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Exact shared-spoke entry for the same physical lifetime field
used to rebase the clipped native probe; no replacement of clocks,
and both unequal endpoint horizons are retained. -/
theorem effective_proxy_physical_signed_spoke_endpoint
    (g : Graph) (u : GraphVertex g) {D S U V : ℝ}
    (hD : 0<D) (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ) (hθ : ∀ e,Continuous (θ e))
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z)
    (p q : ℕ) (a b : effectivePhysicalSpoke g u) :
    let I := effectivePhysicalSpoke g u
    let m := fun x : I=>law x.val
    let r := effectiveProxyFullRimLaw g u law
    let W := fun z=>effectiveMatrixCLM (I:=I)
      (effectiveWeightedLink (effectivePhysicalLink g u D)
        (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z))
    let R := effectiveNativeRimMatrix g u D θ
    let H := effectiveNormalizedSpokeCentre R (fun x : I=>fun z=>Real.exp (-z)*θ x.val z)
    let L := EffectiveSpokePathLength p q
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    (∑ A : {w : Fin (L+1)→I // w 0=a ∧ w (Fin.last L)=b},(-1:ℝ)^L *
      ∫ z,effectiveVertexMeetingMarkKernel (show p+1+(q+1)=L from rfl)
        (effectiveLabelPathLifetimes A.val m r) t s z ∂Measure.pi (fun _ : Fin L=>clockMeasure)) =
    (offLifetimeTail (m a) t*offLifetimeTail (m b) s) *
      effectiveEntryIntegral (volume.restrict (Icc 0 U ×ˢ Icc 0 V)) (fun z=>
        effectiveOperatorMatrix (orderedLinkDyson false z.1 W (fun _=>1) p U) *
        H z * (effectiveOperatorMatrix (orderedLinkDyson false z.2 W (fun _=>1) q V))ᵀ) a b := by
  intro I m r W R H L t s
  have hWc : Continuous W := by
    apply (effective_matrix_clm_continuous (I:=I)).comp
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    exact (continuous_const.mul (hθ y.val)).mul
      (effective_physical_rim_ratio_continuous g u θ hθ x y)
  have hRc : Continuous R := effective_native_rim_matrix_continuous g u D θ hθ
  have hHc : Continuous H := effective_normalized_spoke_centre_continuous R _ hRc
    (fun x=>(Real.continuous_exp.comp continuous_neg).mul (hθ x.val))
  have hData := effective_proxy_measured_signed_spoke_phase_data g u hD law θ hPhys hTail
  exact effective_proxy_signed_spoke_endpoint_entry p q m r
    (effective_proxy_full_rim_law_symmetric g u law)
    (fun x=>hLaw x.val) (fun x y=>effective_proxy_full_rim_law_continuous g u law hLaw x y)
    a b hD hU hV hPhys W H hWc hHc hData.1 hData.2

/-- Exact shared-face entry for the identical field, with a single
central Jacobian instead of the two-centre product. -/
theorem effective_proxy_physical_signed_face_endpoint
    (g : Graph) (u : GraphVertex g) {D S U V : ℝ}
    (hD : 0<D) (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z)
    {L : ℕ} (j : Fin L) (a b : effectivePhysicalSpoke g u) :
    let I := effectivePhysicalSpoke g u
    let m := fun x : I=>law x.val
    let r := effectiveProxyFullRimLaw g u law
    let W := fun z=>effectiveMatrixCLM (I:=I)
      (effectiveWeightedLink (effectivePhysicalLink g u D)
        (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z))
    let R := effectiveNativeRimMatrix g u D θ
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    (∑ A : {w : Fin (L+1)→I // w 0=a ∧ w (Fin.last L)=b},
      (-1:ℝ)^(L+1)*effectiveFixedSharedJoint j A.val m r t s) =
    (offLifetimeTail (m a) t*offLifetimeTail (m b) s) *
      effectiveEntryIntegral (volume.restrict (Icc 0 (min U V))) (fun z=>
        effectiveOperatorMatrix (orderedLinkDyson false z W (fun _=>1) j.val U) *
        (Real.exp z • R z) *
        (effectiveOperatorMatrix (orderedLinkDyson false z W (fun _=>1) j.rev.val V))ᵀ) a b := by
  intro I m r W R t s
  have hData := effective_proxy_measured_positive_mark_data g u hD law θ hPhys hTail
  exact effective_proxy_signed_mark_endpoint_entry j m r
    (effective_proxy_full_rim_law_symmetric g u law)
    (fun x=>(hLaw x.val).continuousOn)
    (fun x y=>(effective_proxy_full_rim_law_continuous g u law hLaw x y).continuousOn)
    a b hD hU hV hPhys W _ hData.1 hData.2

#print axioms effective_proxy_physical_signed_spoke_endpoint
#print axioms effective_proxy_physical_signed_face_endpoint
end
end JSP960.TrueFourCycle

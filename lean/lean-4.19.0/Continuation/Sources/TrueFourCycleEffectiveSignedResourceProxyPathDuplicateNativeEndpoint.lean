module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateNativeField
public import TrueFourCycleEffectiveSignedResourceProxyPathMeasuredPositiveMark
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 8000000 in
theorem effective_proxy_duplicate_native_endpoint
    (g : Graph) (u : GraphVertex g) {D S U V : ℝ}
    (hD : 0<D) (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z)
    (p k q : ℕ) (a b : effectivePhysicalSpoke g u) :
    let I := effectivePhysicalSpoke g u
    let m := fun x : I=>law x.val
    let r := effectiveProxyFullRimLaw g u law
    let L := EffectiveProxyDuplicateLength p k q
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let W := fun z=>effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z)
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    let μ := (effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)
    (∀ z∈Icc 0 S,∀ x y,|W z x y|≤1) →
    (∑ P : {P : Fin (L+1)→I // P 0=a ∧ P (Fin.last L)=b},
      let ν := effectiveLabelPathLifetimes P.val m r
      let A := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
      (A (EffectiveLeftProbeEvent (p+(k+1)) t)).toReal *
        (A (EffectiveRightProbeEvent (q+(k+1)) s)).toReal) =
      (offLifetimeTail (m a) t*offLifetimeTail (m b) s) *
      effectiveEntryIntegral μ (fun z=>
        effectiveOperatorMatrix (orderedLinkDyson false (z.1 0) F (fun _=>1) p U) *
        effectiveDuplicatePathProduct W W (k+1) z.1 (fun j=>z.2 j.rev) *
        (effectiveOperatorMatrix (orderedLinkDyson false (z.2 0) F (fun _=>1) q V))ᵀ) a b := by
  intro I m r L t s W F μ hW
  let A := fun z x y=>effectiveLinkPhaseRate D z *
    effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D z) x y
  have hA (z : ℝ) (hz : z∈Icc 0 S) : A z=W z := by
    change effectiveLinkPhaseRate D z • effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D z)=W z
    apply effective_native_port_ordinary_generator g u hD z θ m r
    · exact fun x=>hTail x.val z hz
    · intro x y
      exact (effective_proxy_full_rim_law_physical g u law x y (hPhys z hz).1).trans
        (effective_proxy_rim_field_phase g u hD _ θ z (fun e=>hTail e z hz) x y)
  have hUmax : max U V≤S := max_le hU.2 hV.2
  rw [effective_proxy_duplicate_endpoint_entry m r
    (effective_proxy_full_rim_law_symmetric g u law)
    (fun x=>hLaw x.val) (fun x y=>effective_proxy_full_rim_law_continuous g u law hLaw x y)
    p k q a b hD hU.1 hV.1 (hPhys U hU).2 (hPhys V hV).2
    (fun z hz x y=>by
      change |A z x y|≤1
      rw [hA z ⟨hz.1,hz.2.trans hUmax⟩]
      exact hW z ⟨hz.1,hz.2.trans hUmax⟩ x y)]
  refine congrArg (fun z=>(offLifetimeTail (m a) t*offLifetimeTail (m b) s)*z) ?_
  exact congrArg (fun M : Matrix I I ℝ=>M a b)
    (effective_proxy_duplicate_native_field_entry A W hU hV hA p k q)

#print axioms effective_proxy_duplicate_native_endpoint
end
end JSP960.TrueFourCycle

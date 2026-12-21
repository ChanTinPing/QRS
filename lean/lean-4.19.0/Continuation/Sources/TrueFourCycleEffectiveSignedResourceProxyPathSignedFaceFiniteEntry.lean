module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhysicalSignedEndpoints
public import TrueFourCycleEffectiveSharedFactorLengthChart
public import TrueFourCycleEffectiveSignedResourceProxyPathRectangularHead
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Any retained set of arm lengths is summed before taking the
absolute value on an occupied physical endpoint. In particular one
may use a triangular cut minus a fixed rectangular head. -/
theorem effective_proxy_physical_signed_face_finite_entry
    (g : Graph) (u : GraphVertex g) {D S U V : ℝ}
    (hD : 0<D) (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z)
    (C : Finset (ℕ×ℕ)) (a b : effectivePhysicalSpoke g u) :
    let I := effectivePhysicalSpoke g u
    let m := fun x : I=>law x.val
    let r := effectiveProxyFullRimLaw g u law
    let W := fun z=>effectiveMatrixCLM (I:=I)
      (effectiveWeightedLink (effectivePhysicalLink g u D)
        (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z))
    let R := effectiveNativeRimMatrix g u D θ
    let H := fun z=>Real.exp z • R z
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let P (p : ℕ×ℕ) := effectiveEntryIntegral (volume.restrict (Icc 0 (min U V))) (fun z=>
        effectiveOperatorMatrix (orderedLinkDyson false z W (fun _=>1) p.1 U) *
        H z * (effectiveOperatorMatrix (orderedLinkDyson false z W (fun _=>1) p.2 V))ᵀ)
    (∑ p∈C,
      let L := p.1+p.2+1
      let j : Fin L := ⟨p.1,by dsimp [L];omega⟩
      ∑ A : {w : Fin (L+1)→I // w 0=a ∧ w (Fin.last L)=b},
        (-1:ℝ)^(L+1)*effectiveFixedSharedJoint j A.val m r t s) =
      (offLifetimeTail (m a) t*offLifetimeTail (m b) s)*(∑ p∈C,P p) a b := by
  intro I m r W R H t s P
  simp only [Matrix.sum_apply,mul_sum]
  apply sum_congr rfl
  intro p _
  let L := p.1+p.2+1
  let j : Fin L := ⟨p.1,by dsimp [L];omega⟩
  have h_j : j.rev.val=p.2 := by
    rw [Fin.val_rev]
    dsimp [j,L]
    omega
  simpa only [P,H,h_j,show j.val=p.1 from rfl] using (effective_proxy_physical_signed_face_endpoint g u hD hU hV
    law hLaw θ hPhys hTail j a b)

#print axioms effective_proxy_physical_signed_face_finite_entry
end
end JSP960.TrueFourCycle

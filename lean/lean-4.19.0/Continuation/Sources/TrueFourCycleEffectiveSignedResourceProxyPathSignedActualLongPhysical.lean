module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualLongNorm
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedInteriorEndpointMass
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedBoundaryEndpointMass
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Physical long-sector bound in the original clock, from two phase bills
on one common private law. Endpoint survival is restored before taking the
occupied norm. No graph-inducedness has been imposed at this stage. -/
theorem effective_proxy_signed_actual_long_from_phases
    (g : Graph) {D S U R B : ℝ} (hD : 0<D) (hU : U∈Set.Icc 0 S)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ) (hθ : ∀ e,Continuous (θ e))
    (hPhys : ∀ z∈Set.Icc 0 S,effectiveLinkPhysicalTime D z∈Set.Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Set.Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=Real.exp (-z)*θ e z)
    (hPos : ∀ e z,z∈Set.Icc 0 S→0 < offLifetimeTail (law e) (effectiveLinkPhysicalTime D z))
    (hUpper : ∀ e,offLifetimeTail (law e) (effectiveLinkPhysicalTime D U)≤2*Real.exp (-U))
    (n K k₀ k₁ d₂ : ℕ)
    (hS : effectiveProxyMixedRetainedLengths n=Finset.Icc 3 K)
    (hd₀ : 3≤k₀+1) (hd₁ : 3≤k₁+1)
    (hI : effectiveProxyPhysicalSignedPhaseMass g D θ K k₀ k₁ U≤R*D*Real.exp U) :
    let t := effectiveLinkPhysicalTime D U
    let len := effectiveProxyMixedRetainedLengths n
    let J := effectiveProxySignedBoundaryLengths len d₂
    let I (v : GraphVertex g) := effectivePhysicalSpoke g v
    let Q (v : GraphVertex g) := effectiveProxyActualBoundaryPhaseTerm g v D U θ law
    let M (v : GraphVertex g) := fun x y=>D*effectivePhysicalLink g v D x y
    let F (v : GraphVertex g) (x y : I v) :=
      ∑ L∈len,∑ w : {w : Fin (L-2+3)→I v // w 0=x ∧ w (Fin.last (L-2+2))=y},
        effectiveProxySignedWordCut false (k₀+1) (k₁+1) d₂
          (fun _ : Fin (L-2+2)=>clockMeasure)
          (effectiveLabelPathLifetimes w.val (fun x=>law x.val) (effectiveProxyFullRimLaw g v law)) t t
    (∀ v p,p∈J→∀ x y,0≤Q v p x y) →
    (∑ v,effectiveOccupiedAbs (M v) (∑ p∈J,Q v p))≤B*D*Real.exp U →
    (∑ v,effectiveOccupiedAbs (M v) (F v))≤(4*R+8*B)*D*Real.exp (-U) := by
  classical
  intro t len J I Q M F hQ hB
  have hInterior := effective_proxy_signed_interior_endpoint_mass
    g hD hU law hLaw θ hθ hPhys hTail hUpper K k₀ k₁ hI
  have hBoundary := effective_proxy_signed_physical_boundary_mass
    g hD hU law hLaw θ hPhys hTail hPos hUpper J hQ hB
  have HH := effective_proxy_signed_actual_long_norm_of_sectors I M
    (fun v x y=>mul_nonneg hD.le (effective_physical_link_nonneg g v hD.le x y))
    (fun _ x=>law x.val) (fun v=>effectiveProxyFullRimLaw g v law)
    t t (d₂:=d₂) hS hd₀ hd₁ hInterior hBoundary
  exact HH.trans_eq (by ring)

#print axioms effective_proxy_signed_actual_long_from_phases
end
end JSP960.TrueFourCycle

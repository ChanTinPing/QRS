module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhaseRestoreAll
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedLongPairReindex
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- In original clock units, the unrestricted (not yet induced)
long interior sectors have the desired grouped physical DQ bound.
The two labels stay fixed through the chronological integrals. -/
theorem effective_proxy_signed_interior_endpoint_mass
    (g : Graph) {D S U R : ℝ} (hD : 0<D) (hU : U∈Set.Icc 0 S)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ) (hθ : ∀ e,Continuous (θ e))
    (hPhys : ∀ z∈Set.Icc 0 S,effectiveLinkPhysicalTime D z∈Set.Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Set.Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z)
    (hUpper : ∀ e,offLifetimeTail (law e) (effectiveLinkPhysicalTime D U)≤2*Real.exp (-U))
    (K k₀ k₁ : ℕ)
    (hPhase : effectiveProxyPhysicalSignedPhaseMass g D θ K k₀ k₁ U≤R*D*Real.exp U) :
    let t := effectiveLinkPhysicalTime D U
    let I (v : GraphVertex g) := effectivePhysicalSpoke g v
    let m (v : GraphVertex g) := fun x : I v=>law x.val
    let r (v : GraphVertex g) := effectiveProxyFullRimLaw g v law
    let A₀ := effectiveProxyTotalLengthPairs K 2\(range (k₀+1) ×ˢ range (k₀+1))
    let A₁ := effectiveProxyTotalLengthPairs K 1\(range (k₁+1) ×ˢ range (k₁+1))
    let G₀ (v : GraphVertex g) (x y : I v) :=
      ∑ p∈A₀,effectiveProxySignedPhysicalSpokePair (m v) (r v) t t x y p.1 p.2
    let G₁ (v : GraphVertex g) (x y : I v) :=
      ∑ p∈A₁,effectiveProxySignedPhysicalFacePair (m v) (r v) t t x y p.1 p.2
    (∑ v : GraphVertex g,(effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (G₀ v)+
      effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (G₁ v)))≤
      (4*R)*D*Real.exp (-U) := by
  classical
  intro t I m r A₀ A₁ G₀ G₁
  let W (v : GraphVertex g) := fun z=>effectiveMatrixCLM (I:=I v)
    (effectiveWeightedLink (effectivePhysicalLink g v D)
      (effectivePhysicalArrivalRatio g v θ z) (effectivePhysicalRimRatio g v θ z))
  let Rim (v : GraphVertex g) := effectiveNativeRimMatrix g v D θ
  let C₀ (v : GraphVertex g) := effectiveNormalizedSpokeCentre (Rim v)
    (fun x : I v=>fun z=>Real.exp (-z)*θ x.val z)
  let C₁ (v : GraphVertex g) := fun z=>Real.exp z • Rim v z
  let F₀ (v : GraphVertex g) := ∑ p∈A₀,effectiveEntryIntegral (volume.restrict (Set.Icc 0 U ×ˢ Set.Icc 0 U))
    (fun z=>effectiveOperatorMatrix (orderedLinkDyson false z.1 (W v) (fun _=>1) p.1 U) *
      C₀ v z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 (W v) (fun _=>1) p.2 U))ᵀ)
  let F₁ (v : GraphVertex g) := ∑ p∈A₁,effectiveEntryIntegral (volume.restrict (Set.Icc 0 U))
    (fun z=>effectiveOperatorMatrix (orderedLinkDyson false z (W v) (fun _=>1) p.1 U) *
      C₁ v z*(effectiveOperatorMatrix (orderedLinkDyson false z (W v) (fun _=>1) p.2 U))ᵀ)
  have h0 (v : GraphVertex g) (x y : I v) :
      G₀ v x y=(offLifetimeTail (m v x) t*offLifetimeTail (m v y) t)*F₀ v x y :=
    effective_proxy_physical_signed_spoke_finite_entry g v hD hU hU law hLaw θ hθ hPhys hTail A₀ x y
  have h1 (v : GraphVertex g) (x y : I v) :
      G₁ v x y=(offLifetimeTail (m v x) t*offLifetimeTail (m v y) t)*F₁ v x y := by
    simpa only [min_self,G₁,F₁,C₁,Rim,W,effectiveProxySignedPhysicalFacePair] using
      (effective_proxy_physical_signed_face_finite_entry g v hD hU hU law hLaw θ hPhys hTail A₁ x y)
  exact effective_proxy_signed_phase_restore_all I
    (fun v x y=>D*effectivePhysicalLink g v D x y) F₀ F₁ G₀ G₁
    (fun v x y=>mul_nonneg hD.le (effective_physical_link_nonneg g v hD.le x y))
    (fun v x=>offLifetimeTail (m v x) t) (fun v x=>⟨ENNReal.toReal_nonneg,hUpper x.val⟩)
    h0 h1 hPhase

#print axioms effective_proxy_signed_interior_endpoint_mass
end
end JSP960.TrueFourCycle

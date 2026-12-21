module

-- Source only. Reindex the two actual unrestricted covariance interiors before any absolute values.
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhysicalLengthReindex
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSpokeFiniteEntry
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedFaceFiniteEntry
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set Finset
open JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 7500000 in
/-- No occupied-mask requirement: arbitrary equal/mixed phase endpoint
word fibres, with exactly the same S that will encode the short cut.
The two signs remain inside the signed arm matrices. -/
theorem adjacent_open_retained_interior_phase_exact
    (g : Graph) (u : GraphVertex g) {D H U V : ℝ}
    (hD : 0<D) (hU : U∈Set.Icc 0 H) (hV : V∈Set.Icc 0 H)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ) (hθ : ∀ e,Continuous (θ e))
    (hPhys : ∀ z∈Set.Icc 0 H,effectiveLinkPhysicalTime D z∈Set.Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Set.Icc 0 H → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z)
    (K : ℕ) (S : Finset ℕ) (hS : S⊆range (K+1))
    (a b : effectivePhysicalSpoke g u) :
    let I := effectivePhysicalSpoke g u
    let P (L : ℕ) := {w : Fin (L+1)→I // w 0=a ∧ w (Fin.last L)=b}
    let t := effectiveLinkPhysicalTime D U
    let s := effectiveLinkPhysicalTime D V
    let m := fun x : I=>law x.val
    let r := effectiveProxyFullRimLaw g u law
    let ν (L : ℕ) (w : P L) := effectiveLabelPathLifetimes w.val m r
    let μ (L : ℕ) := fun _ : Fin L=>clockMeasure
    let F := fun z=>effectiveMatrixCLM (I:=I)
      (effectiveWeightedLink (effectivePhysicalLink g u D)
        (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z))
    let R := effectiveNativeRimMatrix g u D θ
    let Z := effectiveNormalizedSpokeCentre R (fun x : I=>fun z=>Real.exp (-z)*θ x.val z)
    let T (h : ℕ) := (effectiveProxyTotalLengthPairs K h).filter (fun p=>p.1+p.2+h∈S)
    let M₀ (p : ℕ×ℕ) := effectiveEntryIntegral (volume.restrict (Set.Icc 0 U ×ˢ Set.Icc 0 V))
      (fun z=>effectiveOperatorMatrix (orderedLinkDyson false z.1 F (fun _=>1) p.1 U) *
        Z z*(effectiveOperatorMatrix (orderedLinkDyson false z.2 F (fun _=>1) p.2 V))ᵀ)
    let M₁ (p : ℕ×ℕ) := effectiveEntryIntegral (volume.restrict (Set.Icc 0 (min U V)))
      (fun z=>effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p.1 U) *
        (Real.exp z • R z)*(effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p.2 V))ᵀ)
    (∑ L∈S,∑ w : P L,∑ j : Fin (L-1),
      effectiveProxySignedSpokePiece (μ L) (ν L w) t s ⟨j.val+1,by have := j.isLt;omega⟩) +
    (∑ L∈S,∑ w : P L,∑ j : Fin L,effectiveProxySignedFacePiece (μ L) (ν L w) t s j) =
      (m a (Ioi t)).toReal*(m b (Ioi s)).toReal*
        ((∑ p∈T 2,M₀ p)+(∑ p∈T 1,M₁ p)) a b := by
  intro I P t s m r ν μ F R Z T M₀ M₁
  have hRaw := effective_proxy_signed_physical_length_reindex m r t s a b K S hS
  dsimp only at hRaw
  rw [hRaw.1,hRaw.2]
  have hA : (∑ p∈T 2,effectiveProxySignedPhysicalSpokePair m r t s a b p.1 p.2) =
      (offLifetimeTail (m a) t*offLifetimeTail (m b) s)*(∑ p∈T 2,M₀ p) a b :=
    effective_proxy_physical_signed_spoke_finite_entry g u hD hU hV law hLaw θ hθ hPhys hTail (T 2) a b
  have hB : (∑ p∈T 1,effectiveProxySignedPhysicalFacePair m r t s a b p.1 p.2) =
      (offLifetimeTail (m a) t*offLifetimeTail (m b) s)*(∑ p∈T 1,M₁ p) a b :=
    effective_proxy_physical_signed_face_finite_entry g u hD hU hV law hLaw θ hPhys hTail (T 1) a b
  change (∑ p∈T 2,effectiveProxySignedPhysicalSpokePair m r t s a b p.1 p.2) +
    (∑ p∈T 1,effectiveProxySignedPhysicalFacePair m r t s a b p.1 p.2)=_
  rw [hA,hB]
  simp only [offLifetimeTail,Matrix.add_apply,mul_add]

#print axioms adjacent_open_retained_interior_phase_exact
end
end JSP960.TrueFourCycle

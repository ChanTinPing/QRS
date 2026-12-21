module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryNativeEndpoint
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCovariancePieces
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Interval
noncomputable section

/-- Empty-arm finite carrier matching the two actual directions.
The positive generator enters the native exact amplitude; the sign
at each length remains (-1)^(p+1). The second direction evaluates
the reversed endpoints, not a symmetric chronological kernel. -/
theorem effective_proxy_signed_boundary_finite_entry
    (g : Graph) (v : GraphVertex g) {D S U : ℝ}
    (hD : 0<D) (hU : U∈Icc 0 S)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g→ℝ→ℝ)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z)
    (hPos : ∀ e z,z∈Icc 0 S→0<offLifetimeTail (law e) (effectiveLinkPhysicalTime D z))
    (J : Finset ℕ) (a b : effectivePhysicalSpoke g v) :
    let I := effectivePhysicalSpoke g v
    let m := fun x : I=>law x.val
    let r := effectiveProxyFullRimLaw g v law
    let φ := effectiveLinkPhysicalTime D
    let t := φ U
    let W := fun z=>effectiveWeightedLink (effectivePhysicalLink g v D)
      (effectivePhysicalArrivalRatio g v θ z) (effectivePhysicalRimRatio g v θ z)
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    let R := effectiveNativeRimMatrix g v D θ
    let P (p : ℕ) := {P : Fin (p+2)→I // P 0=a ∧ P (Fin.last (p+1))=b}
    let H := effectiveProxyBoundaryNormalizedCentre R m φ t
    let Γ (p : ℕ) := effectiveEntryIntegral (volume.restrict (Icc (0:ℝ) U)) (fun z=>
      effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z)
    ((∑ p∈J,∑ w : P p,effectiveProxySignedSpokePiece (fun _ : Fin (p+1)=>clockMeasure)
      (effectiveLabelPathLifetimes w.val m r) t t (Fin.last (p+1))) =
      (offLifetimeTail (m a) t*offLifetimeTail (m b) t)*(∑ p∈J,(-1:ℝ)^(p+1)*Γ p a b)) ∧
    ((∑ p∈J,∑ w : P p,effectiveProxySignedSpokePiece (fun _ : Fin (p+1)=>clockMeasure)
      (effectiveLabelPathLifetimes w.val m r) t t 0) =
      (offLifetimeTail (m a) t*offLifetimeTail (m b) t)*(∑ p∈J,(-1:ℝ)^(p+1)*Γ p b a)) := by
  intro I m r φ t W F R P H Γ
  have hInterval (p : ℕ) (x y : I) : Γ p x y= ∫ z in (0:ℝ)..U,
      (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z) x y := by
    change (∫ z,(effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z) x y
      ∂volume.restrict (Icc (0:ℝ) U))=_
    rw [intervalIntegral.integral_of_le hU.1,← integral_Icc_eq_integral_Ioc]
  constructor
  · rw [mul_sum]
    refine sum_congr rfl fun p _=>?_
    have h := (effective_proxy_boundary_native_endpoints g v hD hU hU law hLaw θ hPhys hTail hPos p a b).1
    unfold effectiveProxySignedSpokePiece
    rw [←mul_sum]
    simp only [Fin.val_last,Nat.sub_self] 
    rw [hInterval]
    have hp : (∑ w : P p,∫ z,effectiveVertexMeetingMarkKernel (Nat.add_zero (p+1))
        (effectiveLabelPathLifetimes w.val m r) t t z ∂Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
        offLifetimeTail (m a) t*(∫ z in (0:ℝ)..U,
          (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z) a b)*
          offLifetimeTail (m b) t := h
    rw [hp]
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun p _=>?_
    have h := (effective_proxy_boundary_native_endpoints g v hD hU hU law hLaw θ hPhys hTail hPos p a b).2
    unfold effectiveProxySignedSpokePiece
    rw [←mul_sum]
    simp only [Fin.val_zero,Nat.sub_zero]
    rw [hInterval]
    have hp : (∑ w : P p,∫ z,effectiveVertexMeetingMarkKernel (Nat.zero_add (p+1))
        (effectiveLabelPathLifetimes w.val m r) t t z ∂Measure.pi (fun _ : Fin (p+1)=>clockMeasure)) =
        offLifetimeTail (m b) t*(∫ z in (0:ℝ)..U,
          (effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*H z) b a)*
          offLifetimeTail (m a) t := h
    rw [hp]
    ring

#print axioms effective_proxy_signed_boundary_finite_entry
end
end JSP960.TrueFourCycle

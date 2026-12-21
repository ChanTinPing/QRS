module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSpokePhase
public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveCentrePhase
public import TrueFourCycleEffectiveSignedResourceProxyPathAbsentRimLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- The exact measured common field supplies the generator and
deficit-bearing two-arrival centre used in the positive phase word
formula, with no homogeneous replacement. -/
theorem effective_proxy_measured_signed_spoke_phase_data
    (g : Graph) (u : GraphVertex g) {D S : ℝ} (hD : 0<D)
    (law : CutEdge g→Measure ℝ) (θ : CutEdge g→ℝ→ℝ)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z)=
      Real.exp (-z)*θ e z) :
    let I := effectivePhysicalSpoke g u
    let m := fun x : I=>law x.val
    let r := effectiveProxyFullRimLaw g u law
    let W := fun z=>effectiveMatrixCLM (I:=I)
      (effectiveWeightedLink (effectivePhysicalLink g u D)
        (effectivePhysicalArrivalRatio g u θ z) (effectivePhysicalRimRatio g u θ z))
    let H := effectiveNormalizedSpokeCentre (effectiveNativeRimMatrix g u D θ)
      (fun x : I=>fun z=>Real.exp (-z)*θ x.val z)
    (∀ z∈Icc 0 S,effectiveLinkPhaseRate D z • effectiveMatrixCLM (I:=I)
      (effectiveLifetimeTransition m r (effectivePhysicalClockClip (effectiveLinkPhysicalTime D z)))=W z) ∧
    ∀ x∈Icc 0 S,∀ y∈Icc 0 S,
      (effectiveLinkPhaseRate D x*effectiveLinkPhaseRate D y) •
        effectiveSpokeCentralMatrix m r
          (effectivePhysicalClockClip (effectiveLinkPhysicalTime D x))
          (effectivePhysicalClockClip (effectiveLinkPhysicalTime D y))=H (x,y) := by
  intro I m r W H
  let P := fun e=>offLifetimeTail (law e)
  constructor
  · intro z hz
    rw [effective_physical_clock_clip_eq (hPhys z hz)]
    unfold W
    rw [←map_smul]
    apply congrArg (effectiveMatrixCLM (I:=I))
    apply effective_native_port_ordinary_generator g u hD z θ m r
    · exact fun y=>hTail y.val z hz
    · intro a b
      exact (effective_proxy_full_rim_law_physical g u law a b (hPhys z hz).1).trans
        (effective_proxy_rim_field_phase g u hD P θ z (fun e=>hTail e z hz) a b)
  · intro x hx y hy
    rw [effective_physical_clock_clip_eq (hPhys x hx),
      effective_physical_clock_clip_eq (hPhys y hy)]
    have hxy (z : ℝ) (hz : z ∈ ({x,y} : Set ℝ)) : z ∈ Icc 0 S := by
      change z = x ∨ z = y at hz
      rcases hz with h | h
      · exact h.symm ▸ hx
      · exact h.symm ▸ hy
    apply effective_native_port_spoke_centre g u hD x y θ m r
    · exact fun z hz a => hTail a.val z (hxy z hz)
    · intro z hz a b
      exact (effective_proxy_full_rim_law_physical g u law a b (hPhys z (hxy z hz)).1).trans
        (effective_proxy_rim_field_phase g u hD P θ z (fun e => hTail e z (hxy z hz)) a b)

#print axioms effective_proxy_measured_signed_spoke_phase_data
end
end JSP960.TrueFourCycle

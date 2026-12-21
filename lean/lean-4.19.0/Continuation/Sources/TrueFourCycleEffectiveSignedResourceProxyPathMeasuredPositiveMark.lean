module

public import TrueFourCycleEffectiveSignedResourceProxyPathPositiveMarkPhase
public import TrueFourCycleEffectiveSignedResourceProxyPathMeasuredPositivePhase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

/-- The measured common rim supplies one degree-restored Jacobian for the
shared named clock, while both ordinary arms use the same weighted link. -/
theorem effective_proxy_measured_positive_mark_data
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
    (∀ z∈Icc 0 S,effectiveLinkPhaseRate D z • effectiveMatrixCLM (I:=I)
      (effectiveLifetimeTransition m r (effectivePhysicalClockClip (effectiveLinkPhysicalTime D z)))=W z) ∧
    ∀ z∈Icc 0 S,effectiveLinkPhaseRate D z •
      effectiveLifetimeCentral r (effectivePhysicalClockClip (effectiveLinkPhysicalTime D z)) =
        Real.exp z • effectiveNativeRimMatrix g u D θ z := by
  intro I m r W
  refine ⟨(effective_proxy_measured_positive_phase_data g u hD law θ hPhys hTail).1,?_⟩
  intro z hz
  rw [effective_physical_clock_clip_eq (hPhys z hz)]
  ext a b
  change effectiveLinkPhaseRate D z *
      offLifetimeTail (r a b) (effectiveLinkPhysicalTime D z) =
      Real.exp z * effectiveNativeRimMatrix g u D θ z a b
  rw [effective_proxy_full_rim_law_physical g u law a b (hPhys z hz).1,
    effective_proxy_rim_field_phase g u hD _ θ z (fun k=>hTail k z hz) a b,
    effectiveLinkPhaseRate]
  have hExp : Real.exp (2*z) * Real.exp (-z) = Real.exp z := by
    rw [←Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (2*z) * Real.exp (-z)) * effectiveNativeRimMatrix g u D θ z a b := by
      field_simp [hD.ne']; ring
    _ = _ := by rw [hExp]

#print axioms effective_proxy_measured_positive_mark_data
end
end JSP960.TrueFourCycle

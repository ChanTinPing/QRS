module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryCommonLong
public import TrueFourCycleEffectiveSignedResourceProxyPathMeasuredPositiveMark
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators Classical Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Both empty-arm orientations use this scalar-preserving
replacement. The centre has one Jacobian and the opposite
endpoint’s survival appears once, outside the signed sum. -/
theorem effective_proxy_boundary_measured_integral_rebase
    (m : I→Measure ℝ) (r : I→I→Measure ℝ) [∀ i,IsProbabilityMeasure (m i)]
    (W R : ℝ→Matrix I I ℝ) {D S U s : ℝ}
    (hU : U∈Icc 0 S) (hLife : ∀ j,0<offLifetimeTail (m j) s)
    (hW : ∀ z∈Icc 0 S,
      effectiveLinkPhaseRate D z • effectiveLifetimeTransition m r (effectiveLinkPhysicalTime D z)=W z)
    (hR : ∀ z∈Icc 0 S,
      effectiveLinkPhaseRate D z • effectiveLifetimeCentral r (effectiveLinkPhysicalTime D z)=
        Real.exp z • R z)
    (p : ℕ) (u v : I) :
    let φ := effectiveLinkPhysicalTime D
    let d := effectiveLinkPhaseRate D
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (fun i j=>d z*effectiveLifetimeTransition m r (φ z) i j))
    let G := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    let X : ℝ → Matrix I I ℝ := fun z i j=>d z*offLifetimeTail (r i j) (φ z)*effectivePathSpokeCov (m j) (φ z) s
    let Y := effectiveProxyBoundaryNormalizedCentre R m φ s
    (∫ z in (0:ℝ)..U,(effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*X z) u v) =
      (∫ z in (0:ℝ)..U,(effectiveOperatorMatrix (orderedLinkDyson false z G (fun _=>1) p U)*Y z) u v) *
        offLifetimeTail (m v) s := by
  intro φ d F G X Y
  rw [←intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hU.1] at hz
  have hF (t : ℝ) (ht : t∈Icc 0 S) : F t=G t := by
    unfold F G
    exact congrArg (fun M : Matrix I I ℝ=> -effectiveMatrixCLM (I:=I) M) (hW t ht)
  have hDy := effective_dyson_local_field_congr false F G (fun _=>1) (fun _=>1) z U hz.2
    (fun t ht=>hF t ⟨hz.1.trans ht.1,ht.2.trans hU.2⟩) (fun _ _=>rfl) p
  dsimp only
  rw [hDy]
  have hX : X z=Matrix.of (fun i j=>Real.exp z*R z i j*effectivePathSpokeCov (m j) (φ z) s) := by
    ext i j
    have h := congrArg (fun M : Matrix I I ℝ=>M i j) (hR z ⟨hz.1,hz.2.trans hU.2⟩)
    change d z*offLifetimeTail (r i j) (φ z)=Real.exp z*R z i j at h
    simp only [X, Matrix.of_apply, h]
  rw [hX]
  exact effective_proxy_boundary_center_restore R m φ s z hLife
    (effectiveOperatorMatrix (orderedLinkDyson false z G (fun _=>1) p U)) u v

#print axioms effective_proxy_boundary_measured_integral_rebase
end
end JSP960.TrueFourCycle
